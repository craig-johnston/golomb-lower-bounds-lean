import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28143 : Forces 13 101 9 [1,5,0,0,4,7,0,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step28144 : Forces 13 101 9 [1,5,8,0,4,7,0,2,0,0,0,3] [] Required := by
  refine priced 9998 [(714,p 0x65964c4a0a92730939488c41862083102),(715,p 0x6574c94a041ce),(1428,p 0x2e5294)] ?_
  decide +kernel

theorem step28145 : Forces 13 101 9 [1,5,0,8,4,7,0,2,0,0,0,3] [] Required := by
  refine priced 9997 [(500,p 0x65964c4a0b94730939441c834618830c2),(333,p 0x65964c4a0990730839441c834618830c2)] ?_
  decide +kernel

theorem step28146 : Forces 13 101 9 [1,5,0,0,4,7,8,2,0,0,0,3] [] Required := by
  refine priced 10000 [(833,p 0x32cb26250252712930f2c518828c2),(834,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step28147 : Forces 13 101 9 [1,5,0,0,4,7,0,2,8,0,0,3] [] Required := by
  refine priced 10000 [(318,p 0x659314918a41528e612729134618830c2),(186,p 0x659314918a41528e612728d34518828c2),(239,p 0x659314918a41524e610728d34518828c2),(185,p 0x659314918a41524e610728d2c418820c2),(213,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step60323 : Forces 13 101 10 [1,5,0,0,4,7,0,2,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step60324 : Forces 13 101 10 [1,5,9,0,4,7,0,2,0,8,0,3] [] Required := by
  refine priced 68 [(4,p 0x3262d464c4a0a94730939488c41862083102),(1,p 0x3262d464c4a0a92730939468c41852082902),(1,p 0x3262d454a4a089073083942908)] ?_
  decide +kernel

theorem step60325 : Forces 13 101 10 [1,5,0,9,4,7,0,2,0,8,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60326 : Forces 13 101 10 [1,5,0,0,4,7,9,2,0,8,0,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step60327 : Forces 13 101 10 [1,5,0,0,4,7,0,2,9,8,0,3] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step112911 : Forces 13 101 11 [1,5,0,0,4,7,0,2,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step357963 : Forces 13 101 14 [1,5,10,0,4,7,0,2,0,8,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step357964 : Forces 13 101 14 [1,5,10,13,4,7,0,2,0,8,9,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step357965 : Forces 13 101 14 [1,5,10,0,4,7,13,2,0,8,9,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step357966 : Forces 13 101 14 [1,5,10,0,4,7,0,2,13,8,9,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step268496 : Forces 13 101 13 [1,5,10,0,4,7,0,2,0,8,9,3] [] Required := by
  refine splitGap ?_ step357963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357964⟩, True.intro⟩, True.intro⟩, step357965⟩, True.intro⟩, step357966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180582 : Forces 13 101 12 [1,5,10,0,4,7,0,2,0,8,9,3] [] Required := by
  refine advance 10 12 ?_ step268496
  decide +kernel

theorem step112912 : Forces 13 101 11 [1,5,10,0,4,7,0,2,0,8,9,3] [] Required := by
  refine advance 4 6 ?_ step180582
  decide +kernel

theorem step112913 : Forces 13 101 11 [1,5,0,10,4,7,0,2,0,8,9,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step112914 : Forces 13 101 11 [1,5,0,0,4,7,10,2,0,8,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112915 : Forces 13 101 11 [1,5,0,0,4,7,0,2,10,8,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60328 : Forces 13 101 10 [1,5,0,0,4,7,0,2,0,8,9,3] [] Required := by
  refine splitGap ?_ step112911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112912⟩, step112913⟩, True.intro⟩, True.intro⟩, step112914⟩, True.intro⟩, step112915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28148 : Forces 13 101 9 [1,5,0,0,4,7,0,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step60323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60324⟩, step60325⟩, True.intro⟩, True.intro⟩, step60326⟩, True.intro⟩, step60327⟩, True.intro⟩, step60328⟩, True.intro⟩
  decide +kernel

theorem step28149 : Forces 13 101 9 [1,5,0,0,4,7,0,2,0,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step12854 : Forces 13 101 8 [1,5,0,0,4,7,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step28143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28144⟩, step28145⟩, True.intro⟩, True.intro⟩, step28146⟩, True.intro⟩, step28147⟩, step28148⟩, step28149⟩, True.intro⟩
  decide +kernel

theorem step28150 : Forces 13 101 9 [1,5,0,0,4,0,7,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step28151 : Forces 13 101 9 [1,5,8,0,4,0,7,2,0,0,0,3] [] Required := by
  refine priced 33 [(1,p 0x65964c4a0524e4c831468a41852082902),(4,p 0x65954a4a04a4e44831458a41842082102),(1,p 0x6554c94a0318c),(2,p 0x325294)] ?_
  decide +kernel

theorem step28152 : Forces 13 101 9 [1,5,0,8,4,0,7,2,0,0,0,3] [] Required := by
  refine priced 10001 [(182,p 0x65964c4a0524e448314418834518828c2),(727,p 0x65964c4a0524e44831441882c518828c2),(182,p 0x65954a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step28153 : Forces 13 101 9 [1,5,0,0,4,8,7,2,0,0,0,3] [] Required := by
  refine priced 10000 [(833,p 0x32cb26250252712930f2c518828c2),(834,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step28154 : Forces 13 101 9 [1,5,0,0,4,0,7,2,8,0,0,3] [] Required := by
  refine priced 42 [(1,p 0x659314918a40c51cb94629134518828c2),(3,p 0x32c98a48c520990628f2c518828c2)] ?_
  decide +kernel

theorem step28155 : Forces 13 101 9 [1,5,0,0,4,0,7,2,0,8,0,3] [] Required := by
  refine priced 9997 [(98,p 0x64c5a8c98940c49ca92629134518828c2),(686,p 0x64c5a8c98940a49c990629134518828c2),(196,p 0x64c5a8a94940949c890628b24318818c2),(1373,p 0xb5ac18c6),(1372,p 0x5ad6)] ?_
  decide +kernel

theorem step112916 : Forces 13 101 11 [1,5,0,0,4,0,7,2,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268497 : Forces 13 101 13 [1,5,10,0,4,0,7,2,0,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step268498 : Forces 13 101 13 [1,5,10,12,4,0,7,2,0,0,8,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step268499 : Forces 13 101 13 [1,5,10,0,4,12,7,2,0,0,8,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step268500 : Forces 13 101 13 [1,5,10,0,4,0,7,2,12,0,8,3] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520628e4c931489041852082902),(416,p 0xc98a48c520628e4c931478a41852082902)] ?_
  decide +kernel

theorem step357967 : Forces 13 101 14 [1,5,10,0,4,0,7,2,0,12,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step357968 : Forces 13 101 14 [1,5,10,13,4,0,7,2,0,12,8,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step357969 : Forces 13 101 14 [1,5,10,0,4,13,7,2,0,12,8,3] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step357970 : Forces 13 101 14 [1,5,10,0,4,0,7,2,13,12,8,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step268501 : Forces 13 101 13 [1,5,10,0,4,0,7,2,0,12,8,3] [] Required := by
  refine splitGap ?_ step357967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357968⟩, True.intro⟩, step357969⟩, True.intro⟩, True.intro⟩, step357970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180583 : Forces 13 101 12 [1,5,10,0,4,0,7,2,0,0,8,3] [] Required := by
  refine splitGap ?_ step268497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268498⟩, True.intro⟩, step268499⟩, True.intro⟩, True.intro⟩, step268500⟩, step268501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112917 : Forces 13 101 11 [1,5,10,0,4,0,7,2,0,0,8,3] [] Required := by
  refine advance 10 12 ?_ step180583
  decide +kernel

theorem step112918 : Forces 13 101 11 [1,5,0,10,4,0,7,2,0,0,8,3] [] Required := by
  refine priced 10001 [(741,p 0x1964c4a0524e4c831441882c518828c2),(370,p 0x1954a4a04a4e44831431882c518828c2),(741,p 0x5294)] ?_
  decide +kernel

theorem step112919 : Forces 13 101 11 [1,5,0,0,4,10,7,2,0,0,8,3] [] Required := by
  refine priced 9994 [(169,p 0x1964c4a0624e312614929344818840c2),(339,p 0x1964c4a05a4e252612929134518828c2),(1187,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step112920 : Forces 13 101 11 [1,5,0,0,4,0,7,2,10,0,8,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step268502 : Forces 13 101 13 [1,5,0,0,4,0,7,2,0,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268503 : Forces 13 101 13 [1,5,12,0,4,0,7,2,0,10,8,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step268504 : Forces 13 101 13 [1,5,0,12,4,0,7,2,0,10,8,3] [] Required := by
  refine priced 11 [(1,p 0x64c4a0524e4c8314418834518828c2)] ?_
  decide +kernel

theorem step268505 : Forces 13 101 13 [1,5,0,0,4,12,7,2,0,10,8,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step268506 : Forces 13 101 13 [1,5,0,0,4,0,7,2,12,10,8,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step180584 : Forces 13 101 12 [1,5,0,0,4,0,7,2,0,10,8,3] [] Required := by
  refine splitGap ?_ step268502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268503⟩, step268504⟩, True.intro⟩, step268505⟩, True.intro⟩, True.intro⟩, step268506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112921 : Forces 13 101 11 [1,5,0,0,4,0,7,2,0,10,8,3] [] Required := by
  refine advance 10 12 ?_ step180584
  decide +kernel

theorem step60329 : Forces 13 101 10 [1,5,0,0,4,0,7,2,0,0,8,3] [] Required := by
  refine splitGap ?_ step112916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112917⟩, step112918⟩, True.intro⟩, step112919⟩, True.intro⟩, True.intro⟩, step112920⟩, step112921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28156 : Forces 13 101 9 [1,5,0,0,4,0,7,2,0,0,8,3] [] Required := by
  refine advance 6 8 ?_ step60329
  decide +kernel

theorem step12855 : Forces 13 101 8 [1,5,0,0,4,0,7,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step28150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28151⟩, step28152⟩, True.intro⟩, step28153⟩, True.intro⟩, True.intro⟩, step28154⟩, step28155⟩, step28156⟩, True.intro⟩
  decide +kernel

theorem step12856 : Forces 13 101 8 [1,5,0,0,4,0,0,2,7,0,0,3] [] Required := by
  refine priced 10 [(1,p 0xcb2629231482a992628d34518828c2)] ?_
  decide +kernel

theorem step28157 : Forces 13 101 9 [1,5,0,0,4,0,0,2,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60330 : Forces 13 101 10 [1,5,8,0,4,0,0,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step60331 : Forces 13 101 10 [1,5,8,9,4,0,0,2,0,7,0,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step60332 : Forces 13 101 10 [1,5,8,0,4,9,0,2,0,7,0,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step112922 : Forces 13 101 11 [1,5,8,0,4,0,9,2,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step112923 : Forces 13 101 11 [1,5,8,10,4,0,9,2,0,7,0,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step112924 : Forces 13 101 11 [1,5,8,0,4,10,9,2,0,7,0,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step112925 : Forces 13 101 11 [1,5,8,0,4,0,9,2,10,7,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step112926 : Forces 13 101 11 [1,5,8,0,4,0,9,2,0,7,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step60333 : Forces 13 101 10 [1,5,8,0,4,0,9,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step112922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112923⟩, True.intro⟩, step112924⟩, True.intro⟩, True.intro⟩, step112925⟩, True.intro⟩, step112926⟩, True.intro⟩
  decide +kernel

theorem step60334 : Forces 13 101 10 [1,5,8,0,4,0,0,2,9,7,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41754931489041862083102),(104,p 0x3262d4316918b41754931478e41862083102),(48,p 0x3262d4316918b41754831478e41862083102),(19,p 0x3262d4316918b41744831478e41852082902),(200,p 0x3262d4316918b41744831468c41852082902),(200,p 0x3262d4316918b41544831468c41852082902),(19,p 0x3262d4316916b41544831468c41852082902),(19,p 0x3262d4316916b41144731468a41852082902),(57,p 0x3262d4316916b41144731458a41842082102),(38,p 0x19316a18b49144731458a41842082102),(19,p 0xc98b51144631458a41842082102),(915,p 0x3262d444f18c5122106)] ?_
  decide +kernel

theorem step112927 : Forces 13 101 11 [1,5,8,0,4,0,0,2,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831478a41852082902),(1,p 0xc92941344731468841842082102),(1,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step112928 : Forces 13 101 11 [1,5,8,10,4,0,0,2,0,7,9,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step112929 : Forces 13 101 11 [1,5,8,0,4,10,0,2,0,7,9,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step112930 : Forces 13 101 11 [1,5,8,0,4,0,10,2,0,7,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112931 : Forces 13 101 11 [1,5,8,0,4,0,0,2,10,7,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60335 : Forces 13 101 10 [1,5,8,0,4,0,0,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step112927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112928⟩, True.intro⟩, step112929⟩, step112930⟩, True.intro⟩, step112931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28158 : Forces 13 101 9 [1,5,8,0,4,0,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step60330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60331⟩, True.intro⟩, step60332⟩, step60333⟩, True.intro⟩, step60334⟩, True.intro⟩, step60335⟩, True.intro⟩
  decide +kernel

theorem step28159 : Forces 13 101 9 [1,5,0,8,4,0,0,2,0,7,0,3] [] Required := by
  refine priced 9998 [(148,p 0x64c5a8c9894174c8314418834618830c2),(98,p 0x64c5a8c9894154c8314418834618830c2),(148,p 0x64c5a8c9894154c8314418834518828c2),(197,p 0x64c5a8c989415448314418834518828c2),(49,p 0x64c5a8c969415448314418834518828c2),(148,p 0x64c5a8c96941544831441882c518828c2),(197,p 0x64c5a8c96941544831431882c518828c2)] ?_
  decide +kernel

theorem step60336 : Forces 13 101 10 [1,5,0,0,4,8,0,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112932 : Forces 13 101 11 [1,5,9,0,4,8,0,2,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step112933 : Forces 13 101 11 [1,5,9,10,4,8,0,2,0,7,0,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step112934 : Forces 13 101 11 [1,5,9,0,4,8,10,2,0,7,0,3] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step112935 : Forces 13 101 11 [1,5,9,0,4,8,0,2,10,7,0,3] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step180585 : Forces 13 101 12 [1,5,9,0,4,8,0,2,0,7,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step180586 : Forces 13 101 12 [1,5,9,11,4,8,0,2,0,7,10,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step180587 : Forces 13 101 12 [1,5,9,0,4,8,11,2,0,7,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step180588 : Forces 13 101 12 [1,5,9,0,4,8,0,2,11,7,10,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step112936 : Forces 13 101 11 [1,5,9,0,4,8,0,2,0,7,10,3] [] Required := by
  refine splitGap ?_ step180585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180586⟩, True.intro⟩, True.intro⟩, step180587⟩, True.intro⟩, step180588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60337 : Forces 13 101 10 [1,5,9,0,4,8,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step112932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112933⟩, True.intro⟩, True.intro⟩, step112934⟩, True.intro⟩, step112935⟩, True.intro⟩, step112936⟩, True.intro⟩
  decide +kernel

theorem step60338 : Forces 13 101 10 [1,5,0,9,4,8,0,2,0,7,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60339 : Forces 13 101 10 [1,5,0,0,4,8,9,2,0,7,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60340 : Forces 13 101 10 [1,5,0,0,4,8,0,2,9,7,0,3] [] Required := by
  refine priced 17 [(1,p 0x3262d4316918b41524e610728d34518828c2),(1,p 0x3262d4316918b41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step60341 : Forces 13 101 10 [1,5,0,0,4,8,0,2,0,7,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step28160 : Forces 13 101 9 [1,5,0,0,4,8,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step60336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60337⟩, step60338⟩, True.intro⟩, True.intro⟩, step60339⟩, True.intro⟩, step60340⟩, True.intro⟩, step60341⟩, True.intro⟩
  decide +kernel

theorem step60342 : Forces 13 101 10 [1,5,0,0,4,0,8,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step60343 : Forces 13 101 10 [1,5,9,0,4,0,8,2,0,7,0,3] [] Required := by
  refine priced 10000 [(400,p 0x3262d464c4a0524e44831468a41852082902),(933,p 0x3262d454a4a04a4e44831458a41842082102),(267,p 0xc98b515292812939120c5162106),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step60344 : Forces 13 101 10 [1,5,0,9,4,0,8,2,0,7,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e4c8314418834518828c2),(527,p 0x3262d464b4a04a4e44831439882c518828c2),(2105,p 0x5ad6)] ?_
  decide +kernel

theorem step60345 : Forces 13 101 10 [1,5,0,0,4,9,8,2,0,7,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60346 : Forces 13 101 10 [1,5,0,0,4,0,8,2,9,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step180589 : Forces 13 101 12 [1,5,0,0,4,0,8,2,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180590 : Forces 13 101 12 [1,5,11,0,4,0,8,2,0,7,9,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step180591 : Forces 13 101 12 [1,5,0,11,4,0,8,2,0,7,9,3] [] Required := by
  refine priced 10001 [(741,p 0x64c4a0524e4c831441882c518828c2),(370,p 0x54a4a04a4e44831431882c418820c2),(741,p 0x18c6)] ?_
  decide +kernel

theorem step180592 : Forces 13 101 12 [1,5,0,0,4,11,8,2,0,7,9,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step180593 : Forces 13 101 12 [1,5,0,0,4,0,8,2,11,7,9,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step112937 : Forces 13 101 11 [1,5,0,0,4,0,8,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step180589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180590⟩, step180591⟩, True.intro⟩, step180592⟩, True.intro⟩, True.intro⟩, step180593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60347 : Forces 13 101 10 [1,5,0,0,4,0,8,2,0,7,9,3] [] Required := by
  refine advance 6 8 ?_ step112937
  decide +kernel

theorem step28161 : Forces 13 101 9 [1,5,0,0,4,0,8,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step60342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60343⟩, step60344⟩, True.intro⟩, step60345⟩, True.intro⟩, True.intro⟩, step60346⟩, True.intro⟩, step60347⟩, True.intro⟩
  decide +kernel

theorem step28162 : Forces 13 101 9 [1,5,0,0,4,0,0,2,8,7,0,3] [] Required := by
  refine priced 10002 [(75,p 0x64c5a862d231682a990628f34518828c2),(298,p 0x64c5a862d231682a990628f2c518828c2),(75,p 0x64c5a862d2316826990628f2c518828c2),(74,p 0x64c5a862d2316826890628f2c518828c2),(299,p 0x64c5a862d2316826890628d2c518828c2),(75,p 0x3262d4316922890628d2c518818c2),(149,p 0x19316a2278e628d1c318818c2),(373,p 0x19316a2278e628b1c318818c2),(149,p 0x19316a1e78c628b1c318818c2),(75,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step60348 : Forces 13 101 10 [1,5,0,0,4,0,0,2,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60349 : Forces 13 101 10 [1,5,9,0,4,0,0,2,0,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step60350 : Forces 13 101 10 [1,5,0,9,4,0,0,2,0,7,8,3] [] Required := by
  refine priced 9996 [(345,p 0xc989417448314418834518828c2),(345,p 0xc989413448314418834518828c2),(344,p 0xc98941344831441882c518828c2)] ?_
  decide +kernel

theorem step112938 : Forces 13 101 11 [1,5,0,0,4,9,0,2,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112939 : Forces 13 101 11 [1,5,10,0,4,9,0,2,0,7,8,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step112940 : Forces 13 101 11 [1,5,0,10,4,9,0,2,0,7,8,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step112941 : Forces 13 101 11 [1,5,0,0,4,9,10,2,0,7,8,3] [] Required := by
  refine priced 9997 [(526,p 0x64c4a0624e29261292913c618830c2),(1053,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step112942 : Forces 13 101 11 [1,5,0,0,4,9,0,2,10,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step60351 : Forces 13 101 10 [1,5,0,0,4,9,0,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step112938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112939⟩, step112940⟩, True.intro⟩, True.intro⟩, step112941⟩, True.intro⟩, step112942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60352 : Forces 13 101 10 [1,5,0,0,4,0,9,2,0,7,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60353 : Forces 13 101 10 [1,5,0,0,4,0,0,2,9,7,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step28163 : Forces 13 101 9 [1,5,0,0,4,0,0,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step60348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60349⟩, step60350⟩, True.intro⟩, step60351⟩, step60352⟩, True.intro⟩, step60353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12857 : Forces 13 101 8 [1,5,0,0,4,0,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step28157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28158⟩, step28159⟩, True.intro⟩, step28160⟩, step28161⟩, True.intro⟩, step28162⟩, True.intro⟩, step28163⟩, True.intro⟩
  decide +kernel

theorem step28164 : Forces 13 101 9 [1,5,0,0,4,0,0,2,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60354 : Forces 13 101 10 [1,5,8,0,4,0,0,2,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step60355 : Forces 13 101 10 [1,5,8,9,4,0,0,2,0,0,7,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step60356 : Forces 13 101 10 [1,5,8,0,4,9,0,2,0,0,7,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step268507 : Forces 13 101 13 [1,5,8,0,4,0,9,2,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step268508 : Forces 13 101 13 [1,5,8,12,4,0,9,2,0,0,7,3] [] Required := by
  refine priced 10003 [(571,p 0x1964c4a0524e4483143188),(858,p 0x1954a4a04a4e4483143188)] ?_
  decide +kernel

theorem step268509 : Forces 13 101 13 [1,5,8,0,4,12,9,2,0,0,7,3] [] Required := by
  refine priced 10000 [(476,p 0x32a94940949c68a41852082902),(1905,p 0x194c94a02908),(1905,p 0x154c94a02108)] ?_
  decide +kernel

theorem step268510 : Forces 13 101 13 [1,5,8,0,4,0,9,2,12,0,7,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step433977 : Forces 13 101 16 [1,5,8,0,4,0,9,2,0,12,7,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step433978 : Forces 13 101 16 [1,5,8,15,4,0,9,2,0,12,7,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step433979 : Forces 13 101 16 [1,5,8,0,4,15,9,2,0,12,7,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step433980 : Forces 13 101 16 [1,5,8,0,4,0,9,2,15,12,7,3] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902)] ?_
  decide +kernel

theorem step408377 : Forces 13 101 15 [1,5,8,0,4,0,9,2,0,12,7,3] [] Required := by
  refine splitGap ?_ step433977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433978⟩, True.intro⟩, step433979⟩, True.intro⟩, True.intro⟩, step433980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357971 : Forces 13 101 14 [1,5,8,0,4,0,9,2,0,12,7,3] [] Required := by
  refine advance 0 3 ?_ step408377
  decide +kernel

theorem step268511 : Forces 13 101 13 [1,5,8,0,4,0,9,2,0,12,7,3] [] Required := by
  refine advance 1 3 ?_ step357971
  decide +kernel

theorem step180594 : Forces 13 101 12 [1,5,8,0,4,0,9,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step268507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268508⟩, True.intro⟩, step268509⟩, True.intro⟩, True.intro⟩, step268510⟩, step268511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112943 : Forces 13 101 11 [1,5,8,0,4,0,9,2,0,0,7,3] [] Required := by
  refine advance 6 8 ?_ step180594
  decide +kernel

theorem step60357 : Forces 13 101 10 [1,5,8,0,4,0,9,2,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step112943
  decide +kernel

theorem step60358 : Forces 13 101 10 [1,5,8,0,4,0,0,2,9,0,7,3] [] Required := by
  refine priced 10000 [(333,p 0x19314918a4174c931478c41852082902),(334,p 0x19314918a4154c931468c41852082902),(333,p 0x19314918a4134c831468a41852082902),(333,p 0x318c)] ?_
  decide +kernel

theorem step60359 : Forces 13 101 10 [1,5,8,0,4,0,0,2,0,9,7,3] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step28165 : Forces 13 101 9 [1,5,8,0,4,0,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step60354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60355⟩, True.intro⟩, step60356⟩, step60357⟩, True.intro⟩, step60358⟩, step60359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28166 : Forces 13 101 9 [1,5,0,8,4,0,0,2,0,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x32c989415448314418834518828c2)] ?_
  decide +kernel

theorem step60360 : Forces 13 101 10 [1,5,0,0,4,8,0,2,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180595 : Forces 13 101 12 [1,5,9,0,4,8,0,2,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step180596 : Forces 13 101 12 [1,5,9,11,4,8,0,2,0,0,7,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step180597 : Forces 13 101 12 [1,5,9,0,4,8,11,2,0,0,7,3] [] Required := by
  refine priced 10000 [(1667,p 0x6532528162106),(1666,p 0x174c94a02908),(1667,p 0x154c94a02108)] ?_
  decide +kernel

theorem step180598 : Forces 13 101 12 [1,5,9,0,4,8,0,2,11,0,7,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839468a41852082902),(1,p 0x14a50839c2108)] ?_
  decide +kernel

theorem step357972 : Forces 13 101 14 [1,5,9,0,4,8,0,2,0,11,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step357973 : Forces 13 101 14 [1,5,9,13,4,8,0,2,0,11,7,3] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step357974 : Forces 13 101 14 [1,5,9,0,4,8,13,2,0,11,7,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step357975 : Forces 13 101 14 [1,5,9,0,4,8,0,2,13,11,7,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step268512 : Forces 13 101 13 [1,5,9,0,4,8,0,2,0,11,7,3] [] Required := by
  refine splitGap ?_ step357972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357973⟩, True.intro⟩, True.intro⟩, step357974⟩, True.intro⟩, step357975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180599 : Forces 13 101 12 [1,5,9,0,4,8,0,2,0,11,7,3] [] Required := by
  refine advance 4 6 ?_ step268512
  decide +kernel

theorem step112944 : Forces 13 101 11 [1,5,9,0,4,8,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step180595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180596⟩, True.intro⟩, True.intro⟩, step180597⟩, True.intro⟩, step180598⟩, step180599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60361 : Forces 13 101 10 [1,5,9,0,4,8,0,2,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step112944
  decide +kernel

theorem step60362 : Forces 13 101 10 [1,5,0,9,4,8,0,2,0,0,7,3] [] Required := by
  refine priced 9996 [(345,p 0x1964c4a0b90730839441c834518828c2),(345,p 0x1964c4a0990730839441c834518828c2),(344,p 0x1964c4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step60363 : Forces 13 101 10 [1,5,0,0,4,8,9,2,0,0,7,3] [] Required := by
  refine priced 9999 [(714,p 0xcb262502d2712931134518828c2),(715,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step60364 : Forces 13 101 10 [1,5,0,0,4,8,0,2,9,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step180600 : Forces 13 101 12 [1,5,0,0,4,8,0,2,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180601 : Forces 13 101 12 [1,5,11,0,4,8,0,2,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step180602 : Forces 13 101 12 [1,5,0,11,4,8,0,2,0,9,7,3] [] Required := by
  refine priced 9998 [(556,p 0x64c4a0b92730939441c834618830c2),(277,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step180603 : Forces 13 101 12 [1,5,0,0,4,8,11,2,0,9,7,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step180604 : Forces 13 101 12 [1,5,0,0,4,8,0,2,11,9,7,3] [] Required := by
  refine priced 9999 [(952,p 0x1524e610728d34518828c2),(159,p 0x1524e610728d1c318818c2)] ?_
  decide +kernel

theorem step112945 : Forces 13 101 11 [1,5,0,0,4,8,0,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step180600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180601⟩, step180602⟩, True.intro⟩, True.intro⟩, step180603⟩, True.intro⟩, step180604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60365 : Forces 13 101 10 [1,5,0,0,4,8,0,2,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step112945
  decide +kernel

theorem step28167 : Forces 13 101 9 [1,5,0,0,4,8,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step60360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60361⟩, step60362⟩, True.intro⟩, True.intro⟩, step60363⟩, True.intro⟩, step60364⟩, step60365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28168 : Forces 13 101 9 [1,5,0,0,4,0,8,2,0,0,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step28169 : Forces 13 101 9 [1,5,0,0,4,0,0,2,8,0,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step60366 : Forces 13 101 10 [1,5,0,0,4,0,0,2,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60367 : Forces 13 101 10 [1,5,9,0,4,0,0,2,0,8,7,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step60368 : Forces 13 101 10 [1,5,0,9,4,0,0,2,0,8,7,3] [] Required := by
  refine priced 9996 [(345,p 0xc989417448314418834518828c2),(345,p 0xc989413448314418834518828c2),(344,p 0xc98941344831441882c518828c2)] ?_
  decide +kernel

theorem step180605 : Forces 13 101 12 [1,5,0,0,4,9,0,2,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step268513 : Forces 13 101 13 [1,5,11,0,4,9,0,2,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step268514 : Forces 13 101 13 [1,5,11,12,4,9,0,2,0,8,7,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step268515 : Forces 13 101 13 [1,5,11,0,4,9,12,2,0,8,7,3] [] Required := by
  refine priced 10000 [(476,p 0xa94940949c68a41852082902),(1905,p 0x4c94a02908),(1905,p 0x4c94a02108)] ?_
  decide +kernel

theorem step268516 : Forces 13 101 13 [1,5,11,0,4,9,0,2,12,8,7,3] [] Required := by
  refine priced 2 [(1,p 0x839c2908)] ?_
  decide +kernel

theorem step180606 : Forces 13 101 12 [1,5,11,0,4,9,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step268513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268514⟩, True.intro⟩, True.intro⟩, step268515⟩, True.intro⟩, step268516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180607 : Forces 13 101 12 [1,5,0,11,4,9,0,2,0,8,7,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step180608 : Forces 13 101 12 [1,5,0,0,4,9,11,2,0,8,7,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step180609 : Forces 13 101 12 [1,5,0,0,4,9,0,2,11,8,7,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step112946 : Forces 13 101 11 [1,5,0,0,4,9,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step180605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180606⟩, step180607⟩, True.intro⟩, True.intro⟩, step180608⟩, True.intro⟩, step180609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60369 : Forces 13 101 10 [1,5,0,0,4,9,0,2,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step112946
  decide +kernel

theorem step268517 : Forces 13 101 13 [1,5,0,0,4,0,9,2,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268518 : Forces 13 101 13 [1,5,12,0,4,0,9,2,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step357976 : Forces 13 101 14 [1,5,0,12,4,0,9,2,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357977 : Forces 13 101 14 [1,5,13,12,4,0,9,2,0,8,7,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step408378 : Forces 13 101 15 [1,5,0,12,4,13,9,2,0,8,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408379 : Forces 13 101 15 [1,5,14,12,4,13,9,2,0,8,7,3] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step408380 : Forces 13 101 15 [1,5,0,12,4,13,9,2,14,8,7,3] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step357978 : Forces 13 101 14 [1,5,0,12,4,13,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step408378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357979 : Forces 13 101 14 [1,5,0,12,4,0,9,2,13,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268519 : Forces 13 101 13 [1,5,0,12,4,0,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step357976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357977⟩, True.intro⟩, True.intro⟩, step357978⟩, True.intro⟩, True.intro⟩, step357979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357980 : Forces 13 101 14 [1,5,0,0,4,12,9,2,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step357981 : Forces 13 101 14 [1,5,13,0,4,12,9,2,0,8,7,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step408381 : Forces 13 101 15 [1,5,0,13,4,12,9,2,0,8,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408382 : Forces 13 101 15 [1,5,14,13,4,12,9,2,0,8,7,3] [] Required := by
  refine collision 2 4 4 8 27 ?_
  decide +kernel

theorem step408383 : Forces 13 101 15 [1,5,0,13,4,12,9,2,14,8,7,3] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step357982 : Forces 13 101 14 [1,5,0,13,4,12,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step408381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357983 : Forces 13 101 14 [1,5,0,0,4,12,9,2,13,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268520 : Forces 13 101 13 [1,5,0,0,4,12,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step357980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357981⟩, step357982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268521 : Forces 13 101 13 [1,5,0,0,4,0,9,2,12,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step180610 : Forces 13 101 12 [1,5,0,0,4,0,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step268517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268518⟩, step268519⟩, True.intro⟩, step268520⟩, True.intro⟩, True.intro⟩, step268521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112947 : Forces 13 101 11 [1,5,0,0,4,0,9,2,0,8,7,3] [] Required := by
  refine advance 6 8 ?_ step180610
  decide +kernel

theorem step60370 : Forces 13 101 10 [1,5,0,0,4,0,9,2,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step112947
  decide +kernel

theorem step60371 : Forces 13 101 10 [1,5,0,0,4,0,0,2,9,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step28170 : Forces 13 101 9 [1,5,0,0,4,0,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step60366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60367⟩, step60368⟩, True.intro⟩, step60369⟩, step60370⟩, True.intro⟩, step60371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12858 : Forces 13 101 8 [1,5,0,0,4,0,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step28164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28165⟩, step28166⟩, True.intro⟩, step28167⟩, step28168⟩, True.intro⟩, step28169⟩, step28170⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
