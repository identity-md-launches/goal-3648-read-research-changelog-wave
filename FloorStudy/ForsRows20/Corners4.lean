import FloorStudy.ForsRows20.Schema

-- Source: certificates/fors-exclusion/data/q20.json
-- SHA-256: b42dd531665f826e680f52327ee19b912a8100a309e85da1b78ba8c7a1b25b87
namespace FloorStudy.ForsRows20

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def corners4 : List Corner :=
  ⟨28, 9, 11, 19, 0x414a2f44c8f2f83d6a94a22be76f4063241699a640bfcfeea1dce2704170762dd0c26c6d43285cc8a93c92ee26fef89b0bf93e⟩ ::
  ⟨28, 10, 10, 19, 0x32119d60998fc934b83879237c5d96625f46e7af5b844bba1d43369f214f5a586e84e9633bb646ee78ffe9f829dcb0e84c0e63⟩ ::
  ⟨28, 11, 9, 19, 0xac6469024ecfb65546f0f62b8a4116feae0ae940505606aaf190e7af403e1c7a3c83262aac7bcf90210a6497b44f0a7045f22f⟩ ::
  ⟨28, 13, 8, 19, 0x148744671865ae127b446471328e0ac1551c129446c162bb2d5c4178a751a5d8f2315b75c382d7239695f0f8bf3308856687c0⟩ ::
  ⟨28, 15, 7, 19, 0x2fdafd26684d3eaf7d36919431578a70fa675e538e4202a3a947c19cf14ed3560522cc528cc87312ff57e677d4afac67f716dc⟩ ::
  ⟨28, 17, 6, 19, 0x7e0dd29100dfaae48e7874e1e97d4e0065db08312fb27c943f089a198c230b5cac8a4926c1e8d702590105d583173ebd2cca9b2⟩ ::
  ⟨28, 20, 5, 19, 0x1c96bee259c5cd517d81eeb24efef8b2d1bb956583ac5ce1afdea74f1dbb463965afb4a713a9a989edb355d36df8c2a23d1e9aeeb⟩ ::
  ⟨28, 24, 4, 19, 0x3d4066fe12af7fc0865f94425ea0b9a843b0dc75dbd8dd05b6dfab9a5438d70bdb577c82c15894bcb945918a9ce65e7a0eab53f40ab⟩ ::
  ⟨28, 30, 3, 19, 0x55b9e712afdf557c78dac6155a7bd9197767137e83fdeab132a767408055aaeab1bfbaed5a8feb77be1c8df413dcb72d95112f42957d51⟩ ::
  ⟨28, 40, 2, 19, 0x66931d5f13b90d5e5e12d4705b1eb3694f172e7c7c96a148de81ddd1ce88cd9d8c7f247ab6be922ae84255ab2cfab79db4da3ccf8d8f03ec2e⟩ ::
  ⟨28, 60, 1, 19, 0x41876d95b07fd8be61cb638334d3bb674f0e33ccf9307e8bf8aba1ff4648196397bd2318ddf84b082a2f5064a36f584abcc6a97dd7eb47a24ff8856⟩ ::
  ⟨30, 2, 17, 22, 0x1003fffbbf80c098011c4733ddbc380be1c5885953ac9914795b8c78cf5adc693f0a3d7a90bde1f0840188966bdbd0c6815ca1415465c8c42e2d73⟩ ::
  ⟨30, 3, 19, 21, 0x201801f87dc0a8d613d9528b3db14dc14f10cc2017fe10a4416389308a63b9edb2d985f5b273e7bc71611aa30ad953fee33b33c11333eb37⟩ ::
  ⟨30, 4, 16, 22, 0x407016f9643f18469963966fd710f2d40fca4462765b274f5e185d9999596134d6ba90efcc5e151f1fbe3e1f98ab465edc62c507284b6b⟩ ::
  ⟨30, 5, 14, 22, 0x103c167c3b18ff76fde8ba1e2ffdc4fe5abd5fa694a59127245fd70b8999eb59fc7e11e80c5eeb3cdc1485dee72a8e8799f72ffe17497⟩ ::
  ⟨30, 15, 4, 22, 0x2f48b4588d580fc1b24e575030d74848db46290cfa9905d0b689b92fe089af133bead6a8680ccacdb00b7b547d27bef1d725fbaa806c86a5⟩ ::
  ⟨30, 25, 2, 22, 0x3121e92b018e2ee47d44c47a36f570fa930e05197b787e9c7d8dcf3a81a4cf5400262dbe9425a24d3d5f7a46af6a83d766bbc8764246eabd7496⟩ ::
  ⟨30, 37, 1, 22, 0xdb7632bd2d038c79d52a9666e5dfad0c5f047715d68b935acb05f8977cfd4d2ab18a5f58c39661f3514ad0cab53a453ff341110c5ee01ef75bc66bb⟩ ::
  ⟨33, 2, 14, 22, 0x8003ffdfbfa204160094035df4afec4a7c672cdf9559213200e07bba73010c25e56f44842077ff4d9f284623dd3852760cb2180d9507542548e15a⟩ ::
  ⟨33, 2, 19, 21, 0x2000ffffafff06006fe08354f3ffda5ee44828429e5ca1ac5620ae73d665979220b018578119e518d74380fcbd25b301a9a967e353a45488f68a⟩ ::
  ⟨33, 2, 20, 20, 0x8003ffff3ffe0a009fe0835508e544bb17cd5d8d3347d51864609ba525cf60bad13200943434207b16b56c0265680f58689e27a68e59e055238⟩ ::
  ⟨33, 4, 13, 22, 0x801bfebe26fe0dfe3ed3c7874eb71ded8dec098b36bc096e43e2e7e4c8fa566340d36e7309214b8acf5bbb569f38c2cc5a7355b0c66fb734⟩ ::
  ⟨33, 4, 17, 21, 0x801c009e3e89f9c8d0aec054f602a3f98362978dba063902415215e7e06ec72c3e8403431e2f67bf7216804ebfe2cbcb72dc2a488920⟩ ::
  ⟨33, 5, 12, 22, 0x803bf91ba532ace4cc66a18f609dd29548cce06c55c17387678d34a9fa8cdc61be3c6f7289092afc6e34f15f82824539c7f62517de901d⟩ ::
  ⟨33, 5, 13, 21, 0x401dff0de7a15c23223e1d9cc1a451579091bab6d1332c8027c1d6f9833c5fcf6f5fc6447bf122a0a2e9ee33b370f25e94e74ca5c1326⟩ ::
  ⟨33, 6, 11, 22, 0x201ef6cd8829c4f694c6ad4483637acdd0b0980f2cfc4897b9987fd7a1ca0b5233173bf20a66330596df380df59db2f93042842a7b6a1⟩ ::
  ⟨33, 7, 9, 22, 0x101f4cca14868ed95f887f76e0d0a986b9ead50ff13627aa004c685b0ea96ab12db3dbcab88c530a12b7d9b678d8702118c98ed6c6c5db⟩ ::
  ⟨33, 8, 8, 22, 0x81f482a3433f716c067dd0eaea05a9b0fa0c6119344e7ce576b8ab9e84879c01c095125303acdea9b2368c9943faf2c7666e0d9cb728a⟩ ::
  ⟨33, 9, 7, 22, 0x107b3dbd427cb41aaa867b4a6dc76d239b023807ed9a368710fe3c7be14c42d691caa79a13d934209d43c8561cca2081f646f2ce7db108⟩ ::
  ⟨33, 10, 6, 22, 0x8765630ac61532f30edaff89f457e647d34f8a5698d79e3fa2f05720886e797a29dc805249c24b59cef808e6140e3ee0ed83b986ea37f1⟩ ::
  ⟨33, 12, 5, 22, 0x9a9636968b635c68e5c08bccbd588f84b62c2d93643e00ee5c988c55d9f66a662c21366bebca3b8313ca4489ec56d606c8ab2a6eb9f6cf⟩ ::
  ⟨33, 14, 4, 22, 0xd2abc6c145c0014075d74f2f4e505f89ba5c6bfe2af55809efd866ec635114547dced5805203d841b854f4bd08a61529cc8d5b15fd52784⟩ ::
  ⟨33, 18, 3, 22, 0xc34fd76a89ecb11664c47400cedd747d4fb06eb63574b8de9adf3f9ef6769b93dd7a22b3709203236bfe76562a842e35bd3ff91b5ff9a16b⟩ ::
  ⟨33, 24, 2, 22, 0x15f2edad1cb6f2127dca555de10194fd2c3445ca495d4e68e5b4e55d8b7033c9801a831bef5cbe903f86689be1c5612895fd9dd0e263e6df8a7⟩ ::
  ⟨33, 36, 1, 22, 0x43d8378a26d628314051d5ab1014bdf47a84fb8c8eb449823dd5d1ac6e509a8cbb15705d06a7232d7df1bdbadce787948331873e8dae1c4b43cdec⟩ ::
  ⟨36, 1, 18, 22, 0x3ffffffff800008000aaaa8aaaa15559555568883733402d8682d68ac4b8069c3f5da3c186473401bc4aa228216f133d4441671ec0b9bb163e21746c⟩ ::
  ⟨36, 1, 20, 21, 0xfffffffff8000080002aaaa2aaaa555595555022210ccd11c71b1c7023c27b12b3dddbe0b63d5614b49759baab9531ed347bcc567b8be8d92938e18⟩ ::
  ⟨36, 2, 10, 22, 0x10000ff7ff7c81f88037ae8638e07ed0d32beaed468ada5fa59a7e406978e854b662b7bcfb53a82a59bf8331680fe323c1b2c4e9e3d6921cf7e4755e⟩ ::
  ⟨36, 3, 6, 22, 0x4000ba0c251a660012c8500ed0d9582fddd9ef640fccecaa5a985fbd6841206202365bf956de6788f9e8a4b7216460960b9778af860b655d4e508767⟩ ::
  ⟨36, 3, 18, 21, 0x4000bfffd3ff8e0039c015d7e460049905d5a6fc9c5be2ff062240c68c83790b1b98c80a9d3857a488eaec6e3b6badb3aba9f452e6da86d⟩ ::
  ⟨36, 3, 19, 20, 0x8001800007ff7c001d001231f5f0000b01763ce3f678da1e2188c2830f96d0700fbc6c7ab89ef0cebbd66828df5420e24573a9537ac7dd⟩ ::
  ⟨36, 4, 4, 22, 0x100060bc4100d35bbeb4ac1740131b2b590872ea4e64e90bab425ed433a7a2f00599f887a7246930efb48b46a6a360a373fe21a8196dfcbf179557817⟩ ::
  ⟨36, 4, 16, 21, 0x10006fff58fe6e0470bea991300a586e08f42e25d62171bd9b1db50c6dbb52651972f14ebfdccf30f54459ebce2307ffd9a3d5c5f2e13⟩ ::
  ⟨36, 5, 3, 22, 0x200152cb14c980c9cd70d7696447cd7cd8c25c587237438092e749543256618a110c99e457e35a358f71232dabb025684e82c15267aabc3bad6a4fcfb⟩ ::
  []

theorem corners4_checked : ∀ r ∈ corners4, Corner.Checked r := by
  unfold corners4
  -- JSON index 176
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 177
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 178
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 179
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 180
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 181
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 182
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 183
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 184
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 185
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 186
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 187
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 188
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 189
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 190
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 191
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 192
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 193
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 194
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 195
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 196
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 197
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 198
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 199
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 200
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 201
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 202
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 203
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 204
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 205
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 206
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 207
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 208
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 209
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 210
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 211
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 212
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 213
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 214
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 215
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 216
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 217
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 218
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 219
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  simp

end FloorStudy.ForsRows20
