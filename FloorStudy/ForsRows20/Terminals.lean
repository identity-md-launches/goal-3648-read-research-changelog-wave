import FloorStudy.ForsRows20.Schema

-- Source: certificates/fors-exclusion/data/q20.json
-- SHA-256: b42dd531665f826e680f52327ee19b912a8100a309e85da1b78ba8c7a1b25b87
namespace FloorStudy.ForsRows20

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def terminals : List Terminal :=
  ⟨2, 10, 8, 17, 19, 0x6d9d10bf9426abfd5e3de15512884d687832e7afb9ba8ae7336ba36ffae7a73793eef4838aa8bd3ebbab75d3e9a3fb8674a66, 0x6d9d10bf9426abfd5e3de15512884d687832e7afb9ba8ae7336ba36ffae7a73793eef4838aa8bd3ebbab75d3e9a3fba2f4702⟩ ::
  ⟨2, 10, 9, 15, 21, 0x1029e5c44201609df6719398d6c42a0b63aab43fc9723e5ca9ef197dc517c71c71f7315bc9e851eb0fc2059038a4848c13ebff, 0x1029e5c44201609df6719398d6c42a0b63aab43fc9723e5ca9ef197dc517c71c71f7315bc9e851eb0fc2059038a4848fcbcc08⟩ ::
  ⟨2, 11, 8, 16, 20, 0xa660a1c418895643577acb10557dc0e27360b8a4d1a7adc5ca3aab1f8c765a36b4c3763ecb75c55f602363b780abd4727698a, 0xa660a1c418895643577acb10557dc0e27360b8a4d1a7adc5ca3aab1f8c765a36b4c3763ecb75c55f602363b780abd48ef67d3⟩ ::
  ⟨2, 11, 8, 17, 17, 0x14cc5c608e3409b0073888738ea0728384e2a4e54fc4df7c278952fbe44fe64c45e486c47dbd34830844d0a46ff43abf2a57, 0x14cc5c608e3409b0073888738ea0728384e2a4e54fc4df7c278952fbe44fe64c45e486c47dbd34830844d0a46ff43c87290f⟩ ::
  ⟨2, 11, 9, 14, 21, 0x1f0026d883e1662b77f0a4c4abd22c2ed0efe3b2d1449e1f2afb13ecdeea72523cf5cf6dbe3fa2cab20704b7d5dcf9b15b5701, 0x1f0026d883e1662b77f0a4c4abd22c2ed0efe3b2d1449e1f2afb13ecdeea72523cf5cf6dbe3fa2cab20704b7d5dcf9b4a347ba⟩ ::
  ⟨2, 11, 10, 13, 18, 0x32901ba018b523a250a85aec0e751a570dab97189586a0f0d7152047eb2c1e29af484ce85ae9901a8c3c94bf906e63eb592e0, 0x32901ba018b523a250a85aec0e751a570dab97189586a0f0d7152047eb2c1e29af484ce85ae9901a8c3c94bf906e645b3438c⟩ ::
  ⟨2, 12, 7, 18, 18, 0x34e1cb29721341493779eeabded99df44d1917a3719a3a8b7faf2ce2c4d8668e22209d53737b6c8963f58ca066bc0f19e4e84, 0x34e1cb29721341493779eeabded99df44d1917a3719a3a8b7faf2ce2c4d8668e22209d53737b6c8963f58ca066bc0f2744e44⟩ ::
  ⟨2, 12, 8, 16, 16, 0x633548593c1ec15fb9a198a554cd2a7367b1c94472ee4329841da9706c899e370ac11325cc48321d30d51f3ba81b4785964f, 0x633548593c1ec15fb9a198a554cd2a7367b1c94472ee4329841da9706c899e370ac11325cc48321d30d51f3ba81b494d95a5⟩ ::
  ⟨2, 12, 9, 14, 16, 0xd235f8c8cdfdd444551630ccafa90fc3b00e72bc0c6e95ffb0edc15e1caf3241ae076883727a5585e829f28bcc4e030f406f, 0xd235f8c8cdfdd444551630ccafa90fc3b00e72bc0c6e95ffb0edc15e1caf3241ae076883727a5585e829f28bcc4e06c73918⟩ ::
  ⟨2, 12, 10, 12, 21, 0x1eb508ea05619890836a35ccd19d9314b0b4f9d6027a888801944ba0acc759e1610a812757ef509bc0e68fb02f663a0927a82b, 0x1eb508ea05619890836a35ccd19d9314b0b4f9d6027a888801944ba0acc759e1610a812757ef509bc0e68fb02f663a1025858f⟩ ::
  ⟨2, 12, 11, 11, 21, 0x1382e79b38f353088bca4211e35b369f47e56ca23dfe28fdf5264f25e31e798bfa7d060e1511d1595096f07477f29716a77d00, 0x1382e79b38f353088bca4211e35b369f47e56ca23dfe28fdf5264f25e31e798bfa7d060e1511d1595096f07477f2972548d2e0⟩ ::
  ⟨2, 13, 7, 18, 18, 0x606bf7058fa00b69dd50b3c7a7a8e5415a1dfcc506f35902072690595636be47fdebb170eb6517e4f29fc896a329065823f2, 0x606bf7058fa00b69dd50b3c7a7a8e5415a1dfcc506f35902072690595636be47fdebb170eb6517e4f29fc896a329072e23b3⟩ ::
  ⟨2, 13, 8, 15, 19, 0x41e3f99898316462a650558e94774b9c19d76fcedb25a5c72b351446bfdd8f7e56211af1f9de3bf08555b3f8300a6d04306f6, 0x41e3f99898316462a650558e94774b9c19d76fcedb25a5c72b351446bfdd8f7e56211af1f9de3bf08555b3f8300a6d20b065a⟩ ::
  ⟨2, 13, 8, 16, 16, 0x83c8f8b43e7fac78af7046243bdf1d311e82691d6acdc6af5f34d5b8147bfe733ebb74c317062999775a46c279acecfa347, 0x83c8f8b43e7fac78af7046243bdf1d311e82691d6acdc6af5f34d5b8147bfe733ebb74c317062999775a46c279ad097a25d⟩ ::
  ⟨2, 13, 9, 13, 20, 0xce6f1865251b53f6f19d7feca29fb0a30adfd049c7c584b65ddc32da1ddce3fbb12f51f5c65fde336a0eb2423640344648321, 0xce6f1865251b53f6f19d7feca29fb0a30adfd049c7c584b65ddc32da1ddce3fbb12f51f5c65fde336a0eb24236403481c8126⟩ ::
  ⟨2, 13, 9, 14, 14, 0xce793226eda5db2342f711d605923bdea190ac63926383ba635ca0c63ac18992f1ef8015e6596acba1f3707b6088a63d6bb, 0xce793226eda5db2342f711d605923bdea190ac63926383ba635ca0c63ac18992f1ef8015e6596acba1f3707b6088e1bd4b6⟩ ::
  ⟨2, 13, 10, 12, 17, 0x16fcade39e8b1111aab681bb5468357ea34310b615f2868535cf2ef8dd9a784ac0da6ac40b66e0821eedbce715ef6fc501e65, 0x16fcade39e8b1111aab681bb5468357ea34310b615f2868535cf2ef8dd9a784ac0da6ac40b66e0821eedbce715ef7034e1491⟩ ::
  ⟨2, 13, 11, 11, 16, 0xb5ce54690c0b1614da7de62c27e54f8ae2fccf4d08a73136475ced9654885d912660e9f5c2238da75de7438f83871b98e595, 0xb5ce54690c0b1614da7de62c27e54f8ae2fccf4d08a73136475ced9654885d912660e9f5c2238da75de7438f83872a3abad1⟩ ::
  ⟨2, 13, 12, 10, 17, 0x18579b0fb9481fc889493c61ea4689e59eb9869c735f02a9dd337d0b77e2a7120f490809eb58cf95a498682133e449d63a1d9, 0x18579b0fb9481fc889493c61ea4689e59eb9869c735f02a9dd337d0b77e2a7120f490809eb58cf95a498682133e44bb94e5ea⟩ ::
  ⟨2, 13, 13, 9, 20, 0xde45b42b80362b121e2fab336735984e71352a2915e60e8d076298d7179b04208c2cec93b378b5729dbf2046a835b5a33d9f7, 0xde45b42b80362b121e2fab336735984e71352a2915e60e8d076298d7179b04208c2cec93b378b5729dbf2046a835b93fee9b5⟩ ::
  ⟨2, 14, 8, 15, 16, 0xa016440a7c2a63d993db9c65f7c4e4b647c21d66c7969276675679b8a14e7c5fc759cfc2c4a603f2b922837af20636637f30, 0xa016440a7c2a63d993db9c65f7c4e4b647c21d66c7969276675679b8a14e7c5fc759cfc2c4a603f2b922837af206382b7eaa⟩ ::
  ⟨2, 14, 9, 13, 17, 0x182bb9d1b8c19f254705911933ae590e789c1febe3bfeed33a46afb320844e4d5e4e9ebfaa48b2bf6c3e22f88944862765fe6, 0x182bb9d1b8c19f254705911933ae590e789c1febe3bfeed33a46afb320844e4d5e4e9ebfaa48b2bf6c3e22f889448662e5ebe⟩ ::
  ⟨2, 14, 10, 12, 14, 0x20aa0639d9534bcf917e229730e55a6201f44383469caab9da7d6733ff1edb98b4b6f421de5e7eff1dd8810c1dd3a1302b7c, 0x20aa0639d9534bcf917e229730e55a6201f44383469caab9da7d6733ff1edb98b4b6f421de5e7eff1dd8810c1dd3a82e28ce⟩ ::
  ⟨2, 14, 11, 11, 12, 0xc8a213f5e71a5bba6dfceef950c3f8d845533628fe3396a1c7fdd69cf3f211968248d9d727b1e670d7a82232fc1534c41a4, 0xc8a213f5e71a5bba6dfceef950c3f8d845533628fe3396a1c7fdd69cf3f211968248d9d727b1e670d7a82232fc161ee323e⟩ ::
  ⟨2, 14, 13, 9, 16, 0xa3a43e795d373da1bbfd2149bce277b9708d4af5e97289d768a581584d9363b9a2e313f0beadfed1c7c92745ebb4105b1d6b, 0xa3a43e795d373da1bbfd2149bce277b9708d4af5e97289d768a581584d9363b9a2e313f0beadfed1c7c92745ebb44a286636⟩ ::
  []

theorem terminals_checked : ∀ r ∈ terminals, Terminal.Checked r := by
  unfold terminals
  -- JSON index 0
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 1
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 2
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 3
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 4
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 5
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 6
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 7
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 8
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 9
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 10
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 11
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 12
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 13
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 14
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 15
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 16
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 17
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 18
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 19
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 20
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 21
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 22
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 23
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 24
  refine (List.forall_mem_cons (p := Terminal.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  simp

end FloorStudy.ForsRows20
