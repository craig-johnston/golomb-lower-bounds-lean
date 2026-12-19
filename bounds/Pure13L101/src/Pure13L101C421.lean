import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step715 : Forces 13 101 5 [1,0,0,0,0,0,0,2,0,0,0,3] [4] Required := by
  refine priced 18 [(1,p 0x65964c4a09a689e5962882),(1,p 0x6596494a09a279a4922082),(1,p 0x6594c94a089e69638e1882)] ?_
  decide +kernel

theorem step5850 : Forces 13 101 7 [1,4,0,0,0,0,0,2,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x32cb262504d344f2c518828c2),(1,p 0x32cb24a504d13cd24418820c2),(1,p 0x32ca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step12744 : Forces 13 101 8 [1,4,6,0,0,0,0,2,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a278a41852082902),(1,p 0x1965925282689e68841842082102),(1,p 0x1965325282279a2908)] ?_
  decide +kernel

theorem step12745 : Forces 13 101 8 [1,4,6,7,0,0,0,2,0,0,0,3] [] Required := by
  refine priced 10001 [(411,p 0xcb2c9894154d118a40c51852882942),(222,p 0xcb2c9894134d118a40c51852882942),(126,p 0xcb2c96941345118a40a51852882942),(159,p 0xcb2b94941345114a40a51852882942),(601,p 0x6594c94a08a2314a),(32,p 0x6594c94a089a294a),(31,p 0x195494a489a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step27902 : Forces 13 101 9 [1,4,6,0,7,0,0,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step27903 : Forces 13 101 9 [1,4,6,8,7,0,0,2,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c83143988),(1,p 0xcb2c9294134473143188),(1,p 0x6594c94a089e318a)] ?_
  decide +kernel

theorem step27904 : Forces 13 101 9 [1,4,6,0,7,8,0,2,0,0,0,3] [] Required := by
  refine priced 9999 [(769,p 0x65964c4a0a92730839468c41862083102),(769,p 0xcae992940839c2108),(770,p 0x64a52841ce)] ?_
  decide +kernel

theorem step27905 : Forces 13 101 9 [1,4,6,0,7,0,8,2,0,0,0,3] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step27906 : Forces 13 101 9 [1,4,6,0,7,0,0,2,8,0,0,3] [] Required := by
  refine collision 1 3 7 9 10 ?_
  decide +kernel

theorem step59893 : Forces 13 101 10 [1,4,6,0,7,0,0,2,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step59894 : Forces 13 101 10 [1,4,6,9,7,0,0,2,0,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step59895 : Forces 13 101 10 [1,4,6,0,7,9,0,2,0,8,0,3] [] Required := by
  refine priced 9998 [(816,p 0x3262d464c4a0a92730839468c41852082902),(204,p 0x3262d454a4a0990730839468a41852082902),(613,p 0xb5ac41ce),(2040,p 0x5ad6)] ?_
  decide +kernel

theorem step59896 : Forces 13 101 10 [1,4,6,0,7,0,9,2,0,8,0,3] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step59897 : Forces 13 101 10 [1,4,6,0,7,0,0,2,9,8,0,3] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step59898 : Forces 13 101 10 [1,4,6,0,7,0,0,2,0,8,9,3] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step27907 : Forces 13 101 9 [1,4,6,0,7,0,0,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step59893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59894⟩, True.intro⟩, step59895⟩, step59896⟩, True.intro⟩, step59897⟩, True.intro⟩, step59898⟩, True.intro⟩
  decide +kernel

theorem step27908 : Forces 13 101 9 [1,4,6,0,7,0,0,2,0,0,8,3] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step12746 : Forces 13 101 8 [1,4,6,0,7,0,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step27902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27903⟩, True.intro⟩, step27904⟩, step27905⟩, True.intro⟩, step27906⟩, step27907⟩, step27908⟩, True.intro⟩
  decide +kernel

theorem step27909 : Forces 13 101 9 [1,4,6,0,0,7,0,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step27910 : Forces 13 101 9 [1,4,6,8,0,7,0,2,0,0,0,3] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0a92731118a40c51852882942),(222,p 0x65964c4a0992731118a40c51852882942),(126,p 0x65964b4a0990731118a40a51852882942),(159,p 0x6595ca4a0990731114a40a51852882942),(601,p 0x32ca64a50448398314a),(32,p 0xcb2992940839c294a),(31,p 0x32a92948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step27911 : Forces 13 101 9 [1,4,6,0,8,7,0,2,0,0,0,3] [] Required := by
  refine priced 9999 [(714,p 0x65964c4a0a92730839468c41862083102),(715,p 0x32ba64a504473982108),(714,p 0x32a92948839c2108),(714,p 0x2e5294)] ?_
  decide +kernel

theorem step27912 : Forces 13 101 9 [1,4,6,0,0,7,8,2,0,0,0,3] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step27913 : Forces 13 101 9 [1,4,6,0,0,7,0,2,8,0,0,3] [] Required := by
  refine collision 1 3 7 9 10 ?_
  decide +kernel

theorem step59899 : Forces 13 101 10 [1,4,6,0,0,7,0,2,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step59900 : Forces 13 101 10 [1,4,6,9,0,7,0,2,0,8,0,3] [] Required := by
  refine priced 10001 [(411,p 0x3262d464c4a0a92731118a40c51852882942),(222,p 0x3262d464c4a0992731118a40c51852882942),(126,p 0x3262d464b4a0990731118a40a51852882942),(159,p 0x3262d45ca4a0990731114a40a51852882942),(601,p 0x19316a264a50448398314a),(32,p 0x64c5a8992940839c294a),(31,p 0x316b12948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step268006 : Forces 13 101 13 [1,4,6,0,9,7,0,2,0,8,0,3] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step268007 : Forces 13 101 13 [1,4,6,12,9,7,0,2,0,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step268008 : Forces 13 101 13 [1,4,6,0,9,7,12,2,0,8,0,3] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step268009 : Forces 13 101 13 [1,4,6,0,9,7,0,2,12,8,0,3] [] Required := by
  refine priced 10002 [(411,p 0x19316a18b48c5a0a92730839468c41852082902),(222,p 0x19316a18b48c5a0992730839468c41852082902),(126,p 0x19316a18b48b5a0990730839468a41852082902),(159,p 0xc98b50b5a4990730839458a41852082902),(601,p 0xc98b51120e6122106),(32,p 0x3262d420e7122106),(31,p 0xc5ac41ce),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step357562 : Forces 13 101 14 [1,4,6,0,9,7,0,2,0,8,12,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step357563 : Forces 13 101 14 [1,4,6,13,9,7,0,2,0,8,12,3] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step357564 : Forces 13 101 14 [1,4,6,0,9,7,13,2,0,8,12,3] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step357565 : Forces 13 101 14 [1,4,6,0,9,7,0,2,13,8,12,3] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step268010 : Forces 13 101 13 [1,4,6,0,9,7,0,2,0,8,12,3] [] Required := by
  refine splitGap ?_ step357562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357563⟩, True.intro⟩, True.intro⟩, step357564⟩, True.intro⟩, step357565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180067 : Forces 13 101 12 [1,4,6,0,9,7,0,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step268006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268007⟩, True.intro⟩, True.intro⟩, step268008⟩, True.intro⟩, step268009⟩, True.intro⟩, step268010⟩, True.intro⟩
  decide +kernel

theorem step112465 : Forces 13 101 11 [1,4,6,0,9,7,0,2,0,8,0,3] [] Required := by
  refine advance 0 3 ?_ step180067
  decide +kernel

theorem step59901 : Forces 13 101 10 [1,4,6,0,9,7,0,2,0,8,0,3] [] Required := by
  refine advance 1 3 ?_ step112465
  decide +kernel

theorem step59902 : Forces 13 101 10 [1,4,6,0,0,7,9,2,0,8,0,3] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step59903 : Forces 13 101 10 [1,4,6,0,0,7,0,2,9,8,0,3] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step59904 : Forces 13 101 10 [1,4,6,0,0,7,0,2,0,8,9,3] [] Required := by
  refine priced 10000 [(588,p 0xc98941524e62268c41852082902),(883,p 0xa92941120e61a48841842082102),(294,p 0x2a4a504483986922106),(1764,p 0x294a)] ?_
  decide +kernel

theorem step27914 : Forces 13 101 9 [1,4,6,0,0,7,0,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step59899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59900⟩, step59901⟩, True.intro⟩, step59902⟩, True.intro⟩, step59903⟩, True.intro⟩, step59904⟩, True.intro⟩
  decide +kernel

theorem step27915 : Forces 13 101 9 [1,4,6,0,0,7,0,2,0,0,8,3] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step12747 : Forces 13 101 8 [1,4,6,0,0,7,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step27909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27910⟩, step27911⟩, True.intro⟩, step27912⟩, True.intro⟩, step27913⟩, step27914⟩, step27915⟩, True.intro⟩
  decide +kernel

theorem step12748 : Forces 13 101 8 [1,4,6,0,0,0,7,2,0,0,0,3] [] Required := by
  refine priced 10002 [(455,p 0xcb2c94940a49c8a258a41852082902),(1060,p 0xcb2a92940949c89e58841842082102),(303,p 0x32caa4a502527227922106),(455,p 0x6554c94a06962108),(454,p 0x64a528294a)] ?_
  decide +kernel

theorem step12749 : Forces 13 101 8 [1,4,6,0,0,0,0,2,7,0,0,3] [] Required := by
  refine priced 10000 [(233,p 0xcb2629231482a9a668c41852082902),(465,p 0xcb2629231482a9a268c41852082902),(232,p 0xcb2629231482a9a268a41842082102),(698,p 0x64a52889a5922106)] ?_
  decide +kernel

theorem step27916 : Forces 13 101 9 [1,4,6,0,0,0,0,2,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step27917 : Forces 13 101 9 [1,4,6,8,0,0,0,2,0,7,0,3] [] Required := by
  refine priced 10001 [(411,p 0x64c5a8c9894154d118a40c51852882942),(222,p 0x64c5a8c9894134d118a40c51852882942),(126,p 0x64c5a8c96941345118a40a51852882942),(159,p 0x64c5a8b94941345114a40a51852882942),(601,p 0x3262d44c94a08a2314a),(32,p 0x3262d44c94a089a294a),(31,p 0x18b5894a489a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step59905 : Forces 13 101 10 [1,4,6,0,8,0,0,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step59906 : Forces 13 101 10 [1,4,6,9,8,0,0,2,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step268011 : Forces 13 101 13 [1,4,6,0,8,9,0,2,0,7,0,3] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step268012 : Forces 13 101 13 [1,4,6,12,8,9,0,2,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step268013 : Forces 13 101 13 [1,4,6,0,8,9,12,2,0,7,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b519312814938949868c41852082902),(1,p 0x64c5a8a94940949c58a41842082102)] ?_
  decide +kernel

theorem step268014 : Forces 13 101 13 [1,4,6,0,8,9,0,2,12,7,0,3] [] Required := by
  refine priced 10002 [(411,p 0x19316a18b48c5a0a92730839468c41852082902),(222,p 0x19316a18b48c5a0992730839468c41852082902),(126,p 0x19316a18b48b5a0990730839468a41852082902),(159,p 0xc98b50b5a4990730839458a41852082902),(601,p 0xc98b51120e6122106),(32,p 0x3262d420e7122106),(31,p 0xc5ac41ce),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step357566 : Forces 13 101 14 [1,4,6,0,8,9,0,2,0,7,12,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step357567 : Forces 13 101 14 [1,4,6,13,8,9,0,2,0,7,12,3] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step357568 : Forces 13 101 14 [1,4,6,0,8,9,13,2,0,7,12,3] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step357569 : Forces 13 101 14 [1,4,6,0,8,9,0,2,13,7,12,3] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step268015 : Forces 13 101 13 [1,4,6,0,8,9,0,2,0,7,12,3] [] Required := by
  refine splitGap ?_ step357566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357567⟩, True.intro⟩, True.intro⟩, step357568⟩, True.intro⟩, step357569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180068 : Forces 13 101 12 [1,4,6,0,8,9,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step268011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268012⟩, True.intro⟩, True.intro⟩, step268013⟩, True.intro⟩, step268014⟩, True.intro⟩, step268015⟩, True.intro⟩
  decide +kernel

theorem step112466 : Forces 13 101 11 [1,4,6,0,8,9,0,2,0,7,0,3] [] Required := by
  refine advance 0 3 ?_ step180068
  decide +kernel

theorem step59907 : Forces 13 101 10 [1,4,6,0,8,9,0,2,0,7,0,3] [] Required := by
  refine advance 1 3 ?_ step112466
  decide +kernel

theorem step59908 : Forces 13 101 10 [1,4,6,0,8,0,9,2,0,7,0,3] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step59909 : Forces 13 101 10 [1,4,6,0,8,0,0,2,9,7,0,3] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step59910 : Forces 13 101 10 [1,4,6,0,8,0,0,2,0,7,9,3] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step27918 : Forces 13 101 9 [1,4,6,0,8,0,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step59905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59906⟩, True.intro⟩, step59907⟩, step59908⟩, True.intro⟩, step59909⟩, True.intro⟩, step59910⟩, True.intro⟩
  decide +kernel

theorem step59911 : Forces 13 101 10 [1,4,6,0,0,8,0,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step59912 : Forces 13 101 10 [1,4,6,9,0,8,0,2,0,7,0,3] [] Required := by
  refine priced 10001 [(411,p 0x3262d464c4a0a92731118a40c51852882942),(222,p 0x3262d464c4a0992731118a40c51852882942),(126,p 0x3262d464b4a0990731118a40a51852882942),(159,p 0x3262d45ca4a0990731114a40a51852882942),(601,p 0x19316a264a50448398314a),(32,p 0x64c5a8992940839c294a),(31,p 0x316b12948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step268016 : Forces 13 101 13 [1,4,6,0,9,8,0,2,0,7,0,3] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step268017 : Forces 13 101 13 [1,4,6,12,9,8,0,2,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step268018 : Forces 13 101 13 [1,4,6,0,9,8,12,2,0,7,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b519312814938949868c41852082902),(1,p 0x64c5a8a94940949c58a41842082102)] ?_
  decide +kernel

theorem step268019 : Forces 13 101 13 [1,4,6,0,9,8,0,2,12,7,0,3] [] Required := by
  refine priced 10002 [(411,p 0x19316a18b48c5a0a92730839468c41852082902),(222,p 0x19316a18b48c5a0992730839468c41852082902),(126,p 0x19316a18b48b5a0990730839468a41852082902),(159,p 0xc98b50b5a4990730839458a41852082902),(601,p 0xc98b51120e6122106),(32,p 0x3262d420e7122106),(31,p 0xc5ac41ce),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step357570 : Forces 13 101 14 [1,4,6,0,9,8,0,2,0,7,12,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step357571 : Forces 13 101 14 [1,4,6,13,9,8,0,2,0,7,12,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step357572 : Forces 13 101 14 [1,4,6,0,9,8,13,2,0,7,12,3] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step357573 : Forces 13 101 14 [1,4,6,0,9,8,0,2,13,7,12,3] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step268020 : Forces 13 101 13 [1,4,6,0,9,8,0,2,0,7,12,3] [] Required := by
  refine splitGap ?_ step357570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357571⟩, True.intro⟩, True.intro⟩, step357572⟩, True.intro⟩, step357573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180069 : Forces 13 101 12 [1,4,6,0,9,8,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step268016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268017⟩, True.intro⟩, True.intro⟩, step268018⟩, True.intro⟩, step268019⟩, True.intro⟩, step268020⟩, True.intro⟩
  decide +kernel

theorem step112467 : Forces 13 101 11 [1,4,6,0,9,8,0,2,0,7,0,3] [] Required := by
  refine advance 0 3 ?_ step180069
  decide +kernel

theorem step59913 : Forces 13 101 10 [1,4,6,0,9,8,0,2,0,7,0,3] [] Required := by
  refine advance 1 3 ?_ step112467
  decide +kernel

theorem step59914 : Forces 13 101 10 [1,4,6,0,0,8,9,2,0,7,0,3] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step59915 : Forces 13 101 10 [1,4,6,0,0,8,0,2,9,7,0,3] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step59916 : Forces 13 101 10 [1,4,6,0,0,8,0,2,0,7,9,3] [] Required := by
  refine priced 10000 [(588,p 0xc98941524e62268c41852082902),(883,p 0xa92941120e61a48841842082102),(294,p 0x2a4a504483986922106),(1764,p 0x294a)] ?_
  decide +kernel

theorem step27919 : Forces 13 101 9 [1,4,6,0,0,8,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step59911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59912⟩, step59913⟩, True.intro⟩, step59914⟩, True.intro⟩, step59915⟩, True.intro⟩, step59916⟩, True.intro⟩
  decide +kernel

theorem step27920 : Forces 13 101 9 [1,4,6,0,0,0,8,2,0,7,0,3] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step27921 : Forces 13 101 9 [1,4,6,0,0,0,0,2,8,7,0,3] [] Required := by
  refine collision 1 3 7 9 10 ?_
  decide +kernel

theorem step27922 : Forces 13 101 9 [1,4,6,0,0,0,0,2,0,7,8,3] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step12750 : Forces 13 101 8 [1,4,6,0,0,0,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step27916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27917⟩, step27918⟩, step27919⟩, step27920⟩, True.intro⟩, step27921⟩, True.intro⟩, step27922⟩, True.intro⟩
  decide +kernel

theorem step12751 : Forces 13 101 8 [1,4,6,0,0,0,0,2,0,0,7,3] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step5851 : Forces 13 101 7 [1,4,6,0,0,0,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step12744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12745⟩, step12746⟩, step12747⟩, step12748⟩, True.intro⟩, step12749⟩, step12750⟩, step12751⟩, True.intro⟩
  decide +kernel

end Pure13L101
