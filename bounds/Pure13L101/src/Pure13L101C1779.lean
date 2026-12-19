import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19760 : Forces 13 101 8 [2,1,0,0,5,0,0,6,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step19761 : Forces 13 101 8 [2,1,7,0,5,0,0,6,0,0,0,4] [] Required := by
  refine priced 10001 [(571,p 0xcb2c9894154c831468c41862082902),(96,p 0xcb2c98941344831468a41852082902),(190,p 0xcb2b94941344831468a41852082902),(572,p 0xcb299294113c63142908),(571,p 0x655252922318c)] ?_
  decide +kernel

theorem step19762 : Forces 13 101 8 [2,1,0,7,5,0,0,6,0,0,0,4] [] Required := by
  refine priced 9999 [(278,p 0xcb2c9894134c831441882c518828c2),(555,p 0xcb2c9894134c831439882c518828c2),(278,p 0xcb2b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step44437 : Forces 13 101 9 [2,1,0,0,5,7,0,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step44438 : Forces 13 101 9 [2,1,8,0,5,7,0,6,0,0,0,4] [] Required := by
  refine priced 16 [(1,p 0x65964c4a0a92730939468c41862083102),(2,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step44439 : Forces 13 101 9 [2,1,0,8,5,7,0,6,0,0,0,4] [] Required := by
  refine priced 9999 [(175,p 0x65964c4a0a94730939441c83c718838c2),(88,p 0x65964c4a0992730839441c834618830c2),(614,p 0x65964c4a0992730839439c82c518828c2),(88,p 0x65964a4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44440 : Forces 13 101 9 [2,1,0,0,5,7,8,6,0,0,0,4] [] Required := by
  refine priced 10006 [(90,p 0x65964c4a0624e312616929334618830c2),(451,p 0x65964c4a0524e292612929134618830c2),(1171,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step44441 : Forces 13 101 9 [2,1,0,0,5,7,0,6,8,0,0,4] [] Required := by
  refine priced 10000 [(89,p 0x659314918a41930e616729334618830c2),(711,p 0x659314918a41528e612728d34618830c2),(133,p 0x32c94a48a52088e73091c318818c2)] ?_
  decide +kernel

theorem step91601 : Forces 13 101 10 [2,1,0,0,5,7,0,6,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step91602 : Forces 13 101 10 [2,1,9,0,5,7,0,6,0,8,0,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step91603 : Forces 13 101 10 [2,1,0,9,5,7,0,6,0,8,0,4] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step91604 : Forces 13 101 10 [2,1,0,0,5,7,9,6,0,8,0,4] [] Required := by
  refine priced 9999 [(278,p 0x3262d464c4a0624e2d2614929344818840c2),(166,p 0x3262d464c4a0624e29261492912c518828c2),(1167,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step91605 : Forces 13 101 10 [2,1,0,0,5,7,0,6,9,8,0,4] [] Required := by
  refine priced 10000 [(833,p 0x3262d4316918b41324e610728f2c518828c2),(834,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step155059 : Forces 13 101 11 [2,1,0,0,5,7,0,6,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155060 : Forces 13 101 11 [2,1,10,0,5,7,0,6,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155061 : Forces 13 101 11 [2,1,0,10,5,7,0,6,0,8,9,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155062 : Forces 13 101 11 [2,1,0,0,5,7,10,6,0,8,9,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step155063 : Forces 13 101 11 [2,1,0,0,5,7,0,6,10,8,9,4] [] Required := by
  refine priced 99 [(2,p 0x1724e612728f34618830c2),(5,p 0x1524e612728d2c518828c2),(3,p 0x1324e610728d2c518828c2),(1,p 0xe73891c318818c2)] ?_
  decide +kernel

theorem step91606 : Forces 13 101 10 [2,1,0,0,5,7,0,6,0,8,9,4] [] Required := by
  refine splitGap ?_ step155059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155060⟩, step155061⟩, True.intro⟩, True.intro⟩, step155062⟩, True.intro⟩, step155063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44442 : Forces 13 101 9 [2,1,0,0,5,7,0,6,0,8,0,4] [] Required := by
  refine splitGap ?_ step91601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91602⟩, step91603⟩, True.intro⟩, True.intro⟩, step91604⟩, True.intro⟩, step91605⟩, True.intro⟩, step91606⟩, True.intro⟩
  decide +kernel

theorem step44443 : Forces 13 101 9 [2,1,0,0,5,7,0,6,0,0,8,4] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step19763 : Forces 13 101 8 [2,1,0,0,5,7,0,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step44437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44438⟩, step44439⟩, True.intro⟩, True.intro⟩, step44440⟩, True.intro⟩, step44441⟩, step44442⟩, step44443⟩, True.intro⟩
  decide +kernel

theorem step44444 : Forces 13 101 9 [2,1,0,0,5,0,7,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step44445 : Forces 13 101 9 [2,1,8,0,5,0,7,6,0,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x65964a4a0524e4c831468a41852082902),(1,p 0x5ca528318c)] ?_
  decide +kernel

theorem step44446 : Forces 13 101 9 [2,1,0,8,5,0,7,6,0,0,0,4] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step44447 : Forces 13 101 9 [2,1,0,0,5,8,7,6,0,0,0,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step44448 : Forces 13 101 9 [2,1,0,0,5,0,7,6,8,0,0,4] [] Required := by
  refine priced 9996 [(345,p 0x659314918a40b51c992628f2c518828c2),(345,p 0x659314916a40a51c992628f2c518828c2),(344,p 0x659314916a40a51c992628d2c518828c2),(345,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step91607 : Forces 13 101 10 [2,1,0,0,5,0,7,6,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step91608 : Forces 13 101 10 [2,1,9,0,5,0,7,6,0,8,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d45ca4a0524e44831468a41852082902),(2,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step91609 : Forces 13 101 10 [2,1,0,9,5,0,7,6,0,8,0,4] [] Required := by
  refine priced 10005 [(152,p 0x3262d464c4a0524e4c8314418834618830c2),(606,p 0x3262d464c4a04a4e4c831439882c518828c2),(151,p 0x3262d464b4a04a4e4c831439882c518828c2),(152,p 0x3262d45ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step91610 : Forces 13 101 10 [2,1,0,0,5,9,7,6,0,8,0,4] [] Required := by
  refine priced 9999 [(278,p 0x3262d464c4a0624e2d2614929344818840c2),(166,p 0x3262d464c4a0624e29261492912c518828c2),(1167,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step91611 : Forces 13 101 10 [2,1,0,0,5,0,7,6,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step91612 : Forces 13 101 10 [2,1,0,0,5,0,7,6,0,8,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step44449 : Forces 13 101 9 [2,1,0,0,5,0,7,6,0,8,0,4] [] Required := by
  refine splitGap ?_ step91607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91608⟩, step91609⟩, True.intro⟩, step91610⟩, True.intro⟩, True.intro⟩, step91611⟩, True.intro⟩, step91612⟩, True.intro⟩
  decide +kernel

theorem step91613 : Forces 13 101 10 [2,1,0,0,5,0,7,6,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step91614 : Forces 13 101 10 [2,1,9,0,5,0,7,6,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91615 : Forces 13 101 10 [2,1,0,9,5,0,7,6,0,0,8,4] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step91616 : Forces 13 101 10 [2,1,0,0,5,9,7,6,0,0,8,4] [] Required := by
  refine priced 10006 [(222,p 0x1964c4a0624e2d2614929134618830c2),(334,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step91617 : Forces 13 101 10 [2,1,0,0,5,0,7,6,9,0,8,4] [] Required := by
  refine priced 10001 [(309,p 0x19314918a40b51c992628f2c518828c2),(413,p 0x19314916a40a51c992628f2c518828c2),(309,p 0x19314916a40a51c990628d2c518828c2),(103,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step155064 : Forces 13 101 11 [2,1,0,0,5,0,7,6,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155065 : Forces 13 101 11 [2,1,10,0,5,0,7,6,0,9,8,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step155066 : Forces 13 101 11 [2,1,0,10,5,0,7,6,0,9,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155067 : Forces 13 101 11 [2,1,0,0,5,10,7,6,0,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step155068 : Forces 13 101 11 [2,1,0,0,5,0,7,6,10,9,8,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step91618 : Forces 13 101 10 [2,1,0,0,5,0,7,6,0,9,8,4] [] Required := by
  refine splitGap ?_ step155064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155065⟩, step155066⟩, True.intro⟩, step155067⟩, True.intro⟩, True.intro⟩, step155068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44450 : Forces 13 101 9 [2,1,0,0,5,0,7,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step91613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91614⟩, step91615⟩, True.intro⟩, step91616⟩, True.intro⟩, True.intro⟩, step91617⟩, step91618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19764 : Forces 13 101 8 [2,1,0,0,5,0,7,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step44444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44445⟩, step44446⟩, True.intro⟩, step44447⟩, True.intro⟩, True.intro⟩, step44448⟩, step44449⟩, step44450⟩, True.intro⟩
  decide +kernel

theorem step19765 : Forces 13 101 8 [2,1,0,0,5,0,0,6,7,0,0,4] [] Required := by
  refine priced 204 [(3,p 0xcb2629231482ea92628f34618830c2),(4,p 0xcb2629231482ea92628d34618830c2),(3,p 0xcb2629231482a992628d34618830c2),(9,p 0xcb2629231482a990628d2c518828c2),(1,p 0xc5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step44451 : Forces 13 101 9 [2,1,0,0,5,0,0,6,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step44452 : Forces 13 101 9 [2,1,8,0,5,0,0,6,0,7,0,4] [] Required := by
  refine priced 10003 [(625,p 0x64c5a8c9894154c831468a41852082902),(417,p 0x64c5a8b94941344831468a41852082902),(625,p 0x192d6a12948f3463142108),(833,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step44453 : Forces 13 101 9 [2,1,0,8,5,0,0,6,0,7,0,4] [] Required := by
  refine priced 5001 [(173,p 0x64c5a8c9894154c8314418834618830c2),(303,p 0x64c5a8c9894134c831439882c518828c2),(22,p 0xc98b515252822318c2c518828c2)] ?_
  decide +kernel

theorem step91619 : Forces 13 101 10 [2,1,0,0,5,8,0,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step91620 : Forces 13 101 10 [2,1,9,0,5,8,0,6,0,7,0,4] [] Required := by
  refine priced 10002 [(172,p 0x3262d464c4a0a94730939478c41862083102),(345,p 0x3262d464c4a0a92730839478c41862083102),(173,p 0x3262d464c4a0a92730839468c41862082902),(689,p 0x19316a2a4a504473982908),(862,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step91621 : Forces 13 101 10 [2,1,0,9,5,8,0,6,0,7,0,4] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step91622 : Forces 13 101 10 [2,1,0,0,5,8,9,6,0,7,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step91623 : Forces 13 101 10 [2,1,0,0,5,8,0,6,9,7,0,4] [] Required := by
  refine priced 10000 [(833,p 0x3262d4316918b41324e610728f2c518828c2),(834,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step91624 : Forces 13 101 10 [2,1,0,0,5,8,0,6,0,7,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44454 : Forces 13 101 9 [2,1,0,0,5,8,0,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step91619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91620⟩, step91621⟩, True.intro⟩, True.intro⟩, step91622⟩, True.intro⟩, step91623⟩, True.intro⟩, step91624⟩, True.intro⟩
  decide +kernel

theorem step91625 : Forces 13 101 10 [2,1,0,0,5,0,8,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step91626 : Forces 13 101 10 [2,1,9,0,5,0,8,6,0,7,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d45ca4a0524e44831468a41852082902),(2,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step91627 : Forces 13 101 10 [2,1,0,9,5,0,8,6,0,7,0,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step91628 : Forces 13 101 10 [2,1,0,0,5,9,8,6,0,7,0,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step91629 : Forces 13 101 10 [2,1,0,0,5,0,8,6,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step155069 : Forces 13 101 11 [2,1,0,0,5,0,8,6,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155070 : Forces 13 101 11 [2,1,10,0,5,0,8,6,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155071 : Forces 13 101 11 [2,1,0,10,5,0,8,6,0,7,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155072 : Forces 13 101 11 [2,1,0,0,5,10,8,6,0,7,9,4] [] Required := by
  refine priced 10006 [(139,p 0x64c4a0624e292612929134618830c2),(417,p 0x326250292712931134618830c2),(1111,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step155073 : Forces 13 101 11 [2,1,0,0,5,0,8,6,10,7,9,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step91630 : Forces 13 101 10 [2,1,0,0,5,0,8,6,0,7,9,4] [] Required := by
  refine splitGap ?_ step155069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155070⟩, step155071⟩, True.intro⟩, step155072⟩, True.intro⟩, True.intro⟩, step155073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44455 : Forces 13 101 9 [2,1,0,0,5,0,8,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step91625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91626⟩, step91627⟩, True.intro⟩, step91628⟩, True.intro⟩, True.intro⟩, step91629⟩, True.intro⟩, step91630⟩, True.intro⟩
  decide +kernel

theorem step44456 : Forces 13 101 9 [2,1,0,0,5,0,0,6,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step91631 : Forces 13 101 10 [2,1,0,0,5,0,0,6,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step91632 : Forces 13 101 10 [2,1,9,0,5,0,0,6,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91633 : Forces 13 101 10 [2,1,0,9,5,0,0,6,0,7,8,4] [] Required := by
  refine priced 9 [(1,p 0xc98941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step155074 : Forces 13 101 11 [2,1,0,0,5,9,0,6,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155075 : Forces 13 101 11 [2,1,10,0,5,9,0,6,0,7,8,4] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step155076 : Forces 13 101 11 [2,1,0,10,5,9,0,6,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step155077 : Forces 13 101 11 [2,1,0,0,5,9,10,6,0,7,8,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step155078 : Forces 13 101 11 [2,1,0,0,5,9,0,6,10,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step91634 : Forces 13 101 10 [2,1,0,0,5,9,0,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step155074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155075⟩, step155076⟩, True.intro⟩, True.intro⟩, step155077⟩, True.intro⟩, step155078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91635 : Forces 13 101 10 [2,1,0,0,5,0,9,6,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step91636 : Forces 13 101 10 [2,1,0,0,5,0,0,6,9,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step44457 : Forces 13 101 9 [2,1,0,0,5,0,0,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step91631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91632⟩, step91633⟩, True.intro⟩, step91634⟩, step91635⟩, True.intro⟩, step91636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19766 : Forces 13 101 8 [2,1,0,0,5,0,0,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step44451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44452⟩, step44453⟩, True.intro⟩, step44454⟩, step44455⟩, True.intro⟩, step44456⟩, True.intro⟩, step44457⟩, True.intro⟩
  decide +kernel

theorem step44458 : Forces 13 101 9 [2,1,0,0,5,0,0,6,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step44459 : Forces 13 101 9 [2,1,8,0,5,0,0,6,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step44460 : Forces 13 101 9 [2,1,0,8,5,0,0,6,0,0,7,4] [] Required := by
  refine priced 10000 [(556,p 0x32c9894134c831439882c518828c2),(555,p 0x32c96941344831439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step91637 : Forces 13 101 10 [2,1,0,0,5,8,0,6,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step91638 : Forces 13 101 10 [2,1,9,0,5,8,0,6,0,0,7,4] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0990730839468c41862083102),(2,p 0xca64a504473982908),(1,p 0x2e992940839c2108),(2,p 0x2a992940839c2108),(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step91639 : Forces 13 101 10 [2,1,0,9,5,8,0,6,0,0,7,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step91640 : Forces 13 101 10 [2,1,0,0,5,8,9,6,0,0,7,4] [] Required := by
  refine priced 10006 [(222,p 0x1964c4a0624e2d2614929134618830c2),(334,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step91641 : Forces 13 101 10 [2,1,0,0,5,8,0,6,9,0,7,4] [] Required := by
  refine priced 20 [(1,p 0x19314918a41524e612728d34618828c2),(1,p 0x19314918a41524e612728d2c518828c2)] ?_
  decide +kernel

theorem step155079 : Forces 13 101 11 [2,1,0,0,5,8,0,6,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155080 : Forces 13 101 11 [2,1,10,0,5,8,0,6,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155081 : Forces 13 101 11 [2,1,0,10,5,8,0,6,0,9,7,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155082 : Forces 13 101 11 [2,1,0,0,5,8,10,6,0,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step155083 : Forces 13 101 11 [2,1,0,0,5,8,0,6,10,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step91642 : Forces 13 101 10 [2,1,0,0,5,8,0,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step155079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155080⟩, step155081⟩, True.intro⟩, True.intro⟩, step155082⟩, True.intro⟩, step155083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44461 : Forces 13 101 9 [2,1,0,0,5,8,0,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step91637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91638⟩, step91639⟩, True.intro⟩, True.intro⟩, step91640⟩, True.intro⟩, step91641⟩, step91642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91643 : Forces 13 101 10 [2,1,0,0,5,0,8,6,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step91644 : Forces 13 101 10 [2,1,9,0,5,0,8,6,0,0,7,4] [] Required := by
  refine priced 10002 [(968,p 0x1964a4a04a4e44831468a41852082902),(645,p 0xca64a503c63142908),(645,p 0x1525291a318a),(645,p 0x2a4a52),(645,p 0x4a52)] ?_
  decide +kernel

theorem step91645 : Forces 13 101 10 [2,1,0,9,5,0,8,6,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step91646 : Forces 13 101 10 [2,1,0,0,5,9,8,6,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step91647 : Forces 13 101 10 [2,1,0,0,5,0,8,6,9,0,7,4] [] Required := by
  refine priced 10001 [(309,p 0x19314918a40b51c992628f2c518828c2),(413,p 0x19314916a40a51c992628f2c518828c2),(309,p 0x19314916a40a51c990628d2c518828c2),(103,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step155084 : Forces 13 101 11 [2,1,0,0,5,0,8,6,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155085 : Forces 13 101 11 [2,1,10,0,5,0,8,6,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155086 : Forces 13 101 11 [2,1,0,10,5,0,8,6,0,9,7,4] [] Required := by
  refine priced 10000 [(139,p 0x64c4a05a4e4c831441882c518828c2),(417,p 0x64b4a0524e4c831441882c518828c2),(138,p 0x64b4a0524e44831439882c518828c2),(417,p 0x64a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step332465 : Forces 13 101 13 [2,1,0,0,5,10,8,6,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step332466 : Forces 13 101 13 [2,1,12,0,5,10,8,6,0,9,7,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step395711 : Forces 13 101 14 [2,1,0,12,5,10,8,6,0,9,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395712 : Forces 13 101 14 [2,1,13,12,5,10,8,6,0,9,7,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step395713 : Forces 13 101 14 [2,1,0,12,5,10,8,6,13,9,7,4] [] Required := by
  refine collision 4 8 8 11 29 ?_
  decide +kernel

theorem step332467 : Forces 13 101 13 [2,1,0,12,5,10,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step395711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332468 : Forces 13 101 13 [2,1,0,0,5,10,8,6,12,9,7,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step236946 : Forces 13 101 12 [2,1,0,0,5,10,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step332465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332466⟩, step332467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155087 : Forces 13 101 11 [2,1,0,0,5,10,8,6,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step236946
  decide +kernel

theorem step155088 : Forces 13 101 11 [2,1,0,0,5,0,8,6,10,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step91648 : Forces 13 101 10 [2,1,0,0,5,0,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step155084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155085⟩, step155086⟩, True.intro⟩, step155087⟩, True.intro⟩, True.intro⟩, step155088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44462 : Forces 13 101 9 [2,1,0,0,5,0,8,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step91643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91644⟩, step91645⟩, True.intro⟩, step91646⟩, True.intro⟩, True.intro⟩, step91647⟩, step91648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44463 : Forces 13 101 9 [2,1,0,0,5,0,0,6,8,0,7,4] [] Required := by
  refine priced 10003 [(417,p 0x32629231482a992628f2c518828c2),(625,p 0x326292314826990628d2c518828c2),(208,p 0x294a2268c62891c318818c2),(417,p 0x318c)] ?_
  decide +kernel

theorem step91649 : Forces 13 101 10 [2,1,0,0,5,0,0,6,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step91650 : Forces 13 101 10 [2,1,9,0,5,0,0,6,0,8,7,4] [] Required := by
  refine priced 10000 [(769,p 0xc98941344831468a41852082902),(1539,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step91651 : Forces 13 101 10 [2,1,0,9,5,0,0,6,0,8,7,4] [] Required := by
  refine priced 9 [(1,p 0xc98941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step155089 : Forces 13 101 11 [2,1,0,0,5,9,0,6,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155090 : Forces 13 101 11 [2,1,10,0,5,9,0,6,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155091 : Forces 13 101 11 [2,1,0,10,5,9,0,6,0,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step155092 : Forces 13 101 11 [2,1,0,0,5,9,10,6,0,8,7,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step155093 : Forces 13 101 11 [2,1,0,0,5,9,0,6,10,8,7,4] [] Required := by
  refine priced 99 [(2,p 0x1724e612728f34618830c2),(5,p 0x1524e612728d2c518828c2),(3,p 0x1324e610728d2c518828c2),(1,p 0xe73891c318818c2)] ?_
  decide +kernel

theorem step91652 : Forces 13 101 10 [2,1,0,0,5,9,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step155089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155090⟩, step155091⟩, True.intro⟩, True.intro⟩, step155092⟩, True.intro⟩, step155093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91653 : Forces 13 101 10 [2,1,0,0,5,0,9,6,0,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step91654 : Forces 13 101 10 [2,1,0,0,5,0,0,6,9,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step44464 : Forces 13 101 9 [2,1,0,0,5,0,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step91649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91650⟩, step91651⟩, True.intro⟩, step91652⟩, step91653⟩, True.intro⟩, step91654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19767 : Forces 13 101 8 [2,1,0,0,5,0,0,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step44458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44459⟩, step44460⟩, True.intro⟩, step44461⟩, step44462⟩, True.intro⟩, step44463⟩, step44464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8989 : Forces 13 101 7 [2,1,0,0,5,0,0,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step19760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19761⟩, step19762⟩, True.intro⟩, step19763⟩, step19764⟩, True.intro⟩, step19765⟩, step19766⟩, step19767⟩, True.intro⟩
  decide +kernel

end Pure13L101
