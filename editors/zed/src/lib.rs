use zed_extension_api::{self as zed, settings::LspSettings, LanguageServerId, Result};

struct SuperCExtension;

impl zed::Extension for SuperCExtension {
    fn new() -> Self {
        Self
    }

    fn language_server_command(
        &mut self,
        language_server_id: &LanguageServerId,
        worktree: &zed::Worktree,
    ) -> Result<zed::Command> {
        let lsp_settings = LspSettings::for_worktree(language_server_id.as_ref(), worktree).ok();
        let binary = lsp_settings
            .as_ref()
            .and_then(|s| s.binary.as_ref());

        let command = binary
            .and_then(|b| b.path.clone())
            .or_else(|| worktree.which("super-c"))
            .ok_or_else(|| {
                "super-c binary not found on PATH; set lsp.super-c.binary.path in Zed settings.json"
                    .to_string()
            })?;

        let args = binary
            .and_then(|b| b.arguments.clone())
            .unwrap_or_else(|| vec!["lsp".to_string()]);

        Ok(zed::Command {
            command,
            args,
            env: worktree.shell_env(),
        })
    }
}

zed::register_extension!(SuperCExtension);
