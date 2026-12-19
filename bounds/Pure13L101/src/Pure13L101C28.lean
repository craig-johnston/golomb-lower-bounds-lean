import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22221 : Forces 13 101 9 [1,2,0,7,0,0,0,4,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step22222 : Forces 13 101 9 [1,2,8,7,0,0,0,4,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step22223 : Forces 13 101 9 [1,2,0,7,8,0,0,4,0,0,6,5] [] Required := by
  refine priced 21 [(1,p 0x32c9894174c8314418834618830c2),(1,p 0x32c96941544831439882c518828c2)] ?_
  decide +kernel

theorem step50087 : Forces 13 101 10 [1,2,0,7,0,8,0,4,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50088 : Forces 13 101 10 [1,2,9,7,0,8,0,4,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50089 : Forces 13 101 10 [1,2,0,7,9,8,0,4,0,0,6,5] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step100695 : Forces 13 101 11 [1,2,0,7,0,8,9,4,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step100696 : Forces 13 101 11 [1,2,10,7,0,8,9,4,0,0,6,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step100697 : Forces 13 101 11 [1,2,0,7,10,8,9,4,0,0,6,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step100698 : Forces 13 101 11 [1,2,0,7,0,8,9,4,10,0,6,5] [] Required := by
  refine priced 10000 [(667,p 0x64c5245a9029472239482c518828c2),(666,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step100699 : Forces 13 101 11 [1,2,0,7,0,8,9,4,0,10,6,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step50090 : Forces 13 101 10 [1,2,0,7,0,8,9,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step100695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100696⟩, True.intro⟩, step100697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100698⟩, step100699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50091 : Forces 13 101 10 [1,2,0,7,0,8,0,4,9,0,6,5] [] Required := by
  refine priced 10000 [(769,p 0x19314918a41524e622394834518828c2),(385,p 0x192d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step100700 : Forces 13 101 11 [1,2,0,7,0,8,0,4,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100701 : Forces 13 101 11 [1,2,10,7,0,8,0,4,0,9,6,5] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step100702 : Forces 13 101 11 [1,2,0,7,10,8,0,4,0,9,6,5] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b94730839441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step253213 : Forces 13 101 13 [1,2,0,7,0,8,10,4,0,9,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253214 : Forces 13 101 13 [1,2,12,7,0,8,10,4,0,9,6,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step253215 : Forces 13 101 13 [1,2,0,7,12,8,10,4,0,9,6,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step253216 : Forces 13 101 13 [1,2,0,7,0,8,10,4,12,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step165896 : Forces 13 101 12 [1,2,0,7,0,8,10,4,0,9,6,5] [] Required := by
  refine splitGap ?_ step253213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253214⟩, True.intro⟩, step253215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100703 : Forces 13 101 11 [1,2,0,7,0,8,10,4,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165896
  decide +kernel

theorem step100704 : Forces 13 101 11 [1,2,0,7,0,8,0,4,10,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50092 : Forces 13 101 10 [1,2,0,7,0,8,0,4,0,9,6,5] [] Required := by
  refine splitGap ?_ step100700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100701⟩, True.intro⟩, step100702⟩, True.intro⟩, step100703⟩, True.intro⟩, step100704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22224 : Forces 13 101 9 [1,2,0,7,0,8,0,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step50087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50088⟩, True.intro⟩, step50089⟩, True.intro⟩, step50090⟩, True.intro⟩, step50091⟩, step50092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50093 : Forces 13 101 10 [1,2,0,7,0,0,8,4,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step50094 : Forces 13 101 10 [1,2,9,7,0,0,8,4,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50095 : Forces 13 101 10 [1,2,0,7,9,0,8,4,0,0,6,5] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step100705 : Forces 13 101 11 [1,2,0,7,0,9,8,4,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step100706 : Forces 13 101 11 [1,2,10,7,0,9,8,4,0,0,6,5] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step100707 : Forces 13 101 11 [1,2,0,7,10,9,8,4,0,0,6,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step100708 : Forces 13 101 11 [1,2,0,7,0,9,8,4,10,0,6,5] [] Required := by
  refine priced 10000 [(667,p 0x64c5245a9029472239482c518828c2),(666,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step100709 : Forces 13 101 11 [1,2,0,7,0,9,8,4,0,10,6,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step50096 : Forces 13 101 10 [1,2,0,7,0,9,8,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step100705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100706⟩, True.intro⟩, step100707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100708⟩, step100709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50097 : Forces 13 101 10 [1,2,0,7,0,0,8,4,9,0,6,5] [] Required := by
  refine priced 10002 [(529,p 0x19314918a40b51c9a239482c518828c2),(265,p 0x19314914a40a51c9a239482c518828c2),(158,p 0x64b52499e314824418820c2),(159,p 0x64a52499e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step100710 : Forces 13 101 11 [1,2,0,7,0,0,8,4,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100711 : Forces 13 101 11 [1,2,10,7,0,0,8,4,0,9,6,5] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step349117 : Forces 13 101 14 [1,2,0,7,10,0,8,4,0,9,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349118 : Forces 13 101 14 [1,2,13,7,10,0,8,4,0,9,6,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step403972 : Forces 13 101 15 [1,2,0,7,10,13,8,4,0,9,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step403973 : Forces 13 101 15 [1,2,14,7,10,13,8,4,0,9,6,5] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step403974 : Forces 13 101 15 [1,2,0,7,10,13,8,4,14,9,6,5] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step349119 : Forces 13 101 14 [1,2,0,7,10,13,8,4,0,9,6,5] [] Required := by
  refine splitGap ?_ step403972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349120 : Forces 13 101 14 [1,2,0,7,10,0,8,4,13,9,6,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step253217 : Forces 13 101 13 [1,2,0,7,10,0,8,4,0,9,6,5] [] Required := by
  refine splitGap ?_ step349117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349118⟩, True.intro⟩, True.intro⟩, step349119⟩, True.intro⟩, True.intro⟩, step349120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165897 : Forces 13 101 12 [1,2,0,7,10,0,8,4,0,9,6,5] [] Required := by
  refine advance 6 8 ?_ step253217
  decide +kernel

theorem step100712 : Forces 13 101 11 [1,2,0,7,10,0,8,4,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165897
  decide +kernel

theorem step349121 : Forces 13 101 14 [1,2,0,7,0,10,8,4,0,9,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349122 : Forces 13 101 14 [1,2,13,7,0,10,8,4,0,9,6,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349123 : Forces 13 101 14 [1,2,0,7,13,10,8,4,0,9,6,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step349124 : Forces 13 101 14 [1,2,0,7,0,10,8,4,13,9,6,5] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step253218 : Forces 13 101 13 [1,2,0,7,0,10,8,4,0,9,6,5] [] Required := by
  refine splitGap ?_ step349121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349122⟩, True.intro⟩, step349123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165898 : Forces 13 101 12 [1,2,0,7,0,10,8,4,0,9,6,5] [] Required := by
  refine advance 6 8 ?_ step253218
  decide +kernel

theorem step100713 : Forces 13 101 11 [1,2,0,7,0,10,8,4,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165898
  decide +kernel

theorem step100714 : Forces 13 101 11 [1,2,0,7,0,0,8,4,10,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step50098 : Forces 13 101 10 [1,2,0,7,0,0,8,4,0,9,6,5] [] Required := by
  refine splitGap ?_ step100710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100711⟩, True.intro⟩, step100712⟩, step100713⟩, True.intro⟩, True.intro⟩, step100714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22225 : Forces 13 101 9 [1,2,0,7,0,0,8,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step50093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50094⟩, True.intro⟩, step50095⟩, step50096⟩, True.intro⟩, True.intro⟩, step50097⟩, step50098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22226 : Forces 13 101 9 [1,2,0,7,0,0,0,4,8,0,6,5] [] Required := by
  refine priced 10000 [(256,p 0x32629231482a9a2394834618830c2),(513,p 0x32629231482a9a239482c518828c2),(385,p 0x325a9229482689a314824418820c2),(384,p 0x1e318c)] ?_
  decide +kernel

theorem step50099 : Forces 13 101 10 [1,2,0,7,0,0,0,4,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step50100 : Forces 13 101 10 [1,2,9,7,0,0,0,4,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100715 : Forces 13 101 11 [1,2,0,7,9,0,0,4,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step100716 : Forces 13 101 11 [1,2,10,7,9,0,0,4,0,8,6,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step100717 : Forces 13 101 11 [1,2,0,7,9,10,0,4,0,8,6,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step100718 : Forces 13 101 11 [1,2,0,7,9,0,10,4,0,8,6,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step100719 : Forces 13 101 11 [1,2,0,7,9,0,0,4,10,8,6,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50101 : Forces 13 101 10 [1,2,0,7,9,0,0,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step100715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100716⟩, True.intro⟩, True.intro⟩, step100717⟩, step100718⟩, True.intro⟩, step100719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100720 : Forces 13 101 11 [1,2,0,7,0,9,0,4,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100721 : Forces 13 101 11 [1,2,10,7,0,9,0,4,0,8,6,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step100722 : Forces 13 101 11 [1,2,0,7,10,9,0,4,0,8,6,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step100723 : Forces 13 101 11 [1,2,0,7,0,9,10,4,0,8,6,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step100724 : Forces 13 101 11 [1,2,0,7,0,9,0,4,10,8,6,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50102 : Forces 13 101 10 [1,2,0,7,0,9,0,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step100720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100721⟩, True.intro⟩, step100722⟩, True.intro⟩, step100723⟩, True.intro⟩, step100724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100725 : Forces 13 101 11 [1,2,0,7,0,0,9,4,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100726 : Forces 13 101 11 [1,2,10,7,0,0,9,4,0,8,6,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step253219 : Forces 13 101 13 [1,2,0,7,10,0,9,4,0,8,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step253220 : Forces 13 101 13 [1,2,12,7,10,0,9,4,0,8,6,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step432198 : Forces 13 101 16 [1,2,0,7,10,12,9,4,0,8,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432199 : Forces 13 101 16 [1,2,15,7,10,12,9,4,0,8,6,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step432200 : Forces 13 101 16 [1,2,0,7,10,12,9,4,15,8,6,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step403975 : Forces 13 101 15 [1,2,0,7,10,12,9,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step432198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349125 : Forces 13 101 14 [1,2,0,7,10,12,9,4,0,8,6,5] [] Required := by
  refine advance 9 11 ?_ step403975
  decide +kernel

theorem step253221 : Forces 13 101 13 [1,2,0,7,10,12,9,4,0,8,6,5] [] Required := by
  refine advance 6 8 ?_ step349125
  decide +kernel

theorem step253222 : Forces 13 101 13 [1,2,0,7,10,0,9,4,12,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step165899 : Forces 13 101 12 [1,2,0,7,10,0,9,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step253219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253220⟩, True.intro⟩, True.intro⟩, step253221⟩, True.intro⟩, True.intro⟩, step253222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100727 : Forces 13 101 11 [1,2,0,7,10,0,9,4,0,8,6,5] [] Required := by
  refine advance 10 12 ?_ step165899
  decide +kernel

theorem step100728 : Forces 13 101 11 [1,2,0,7,0,10,9,4,0,8,6,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step100729 : Forces 13 101 11 [1,2,0,7,0,0,9,4,10,8,6,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50103 : Forces 13 101 10 [1,2,0,7,0,0,9,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step100725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100726⟩, True.intro⟩, step100727⟩, step100728⟩, True.intro⟩, True.intro⟩, step100729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50104 : Forces 13 101 10 [1,2,0,7,0,0,0,4,9,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step22227 : Forces 13 101 9 [1,2,0,7,0,0,0,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step50099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50100⟩, True.intro⟩, step50101⟩, step50102⟩, step50103⟩, True.intro⟩, step50104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10423 : Forces 13 101 8 [1,2,0,7,0,0,0,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step22221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22222⟩, True.intro⟩, step22223⟩, step22224⟩, step22225⟩, True.intro⟩, step22226⟩, step22227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22228 : Forces 13 101 9 [1,2,0,0,7,0,0,4,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22229 : Forces 13 101 9 [1,2,8,0,7,0,0,4,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step22230 : Forces 13 101 9 [1,2,0,8,7,0,0,4,0,0,6,5] [] Required := by
  refine priced 21 [(1,p 0x32c9894174c8314418834618830c2),(1,p 0x32c96941544831439882c518828c2)] ?_
  decide +kernel

theorem step50105 : Forces 13 101 10 [1,2,0,0,7,8,0,4,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step50106 : Forces 13 101 10 [1,2,9,0,7,8,0,4,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50107 : Forces 13 101 10 [1,2,0,9,7,8,0,4,0,0,6,5] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step50108 : Forces 13 101 10 [1,2,0,0,7,8,9,4,0,0,6,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step50109 : Forces 13 101 10 [1,2,0,0,7,8,0,4,9,0,6,5] [] Required := by
  refine priced 10001 [(241,p 0x19314918a41724e612729134618830c2),(723,p 0x19314918a41524e610728d2c518828c2),(120,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step50110 : Forces 13 101 10 [1,2,0,0,7,8,0,4,0,9,6,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step22231 : Forces 13 101 9 [1,2,0,0,7,8,0,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step50105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50106⟩, step50107⟩, True.intro⟩, True.intro⟩, step50108⟩, True.intro⟩, step50109⟩, step50110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50111 : Forces 13 101 10 [1,2,0,0,7,0,8,4,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step50112 : Forces 13 101 10 [1,2,9,0,7,0,8,4,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50113 : Forces 13 101 10 [1,2,0,9,7,0,8,4,0,0,6,5] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step50114 : Forces 13 101 10 [1,2,0,0,7,9,8,4,0,0,6,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step50115 : Forces 13 101 10 [1,2,0,0,7,0,8,4,9,0,6,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step100730 : Forces 13 101 11 [1,2,0,0,7,0,8,4,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step100731 : Forces 13 101 11 [1,2,10,0,7,0,8,4,0,9,6,5] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step349126 : Forces 13 101 14 [1,2,0,10,7,0,8,4,0,9,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349127 : Forces 13 101 14 [1,2,13,10,7,0,8,4,0,9,6,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349128 : Forces 13 101 14 [1,2,0,10,7,13,8,4,0,9,6,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step349129 : Forces 13 101 14 [1,2,0,10,7,0,8,4,13,9,6,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step253223 : Forces 13 101 13 [1,2,0,10,7,0,8,4,0,9,6,5] [] Required := by
  refine splitGap ?_ step349126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349127⟩, True.intro⟩, True.intro⟩, step349128⟩, True.intro⟩, True.intro⟩, step349129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165900 : Forces 13 101 12 [1,2,0,10,7,0,8,4,0,9,6,5] [] Required := by
  refine advance 6 8 ?_ step253223
  decide +kernel

theorem step100732 : Forces 13 101 11 [1,2,0,10,7,0,8,4,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165900
  decide +kernel

theorem step100733 : Forces 13 101 11 [1,2,0,0,7,10,8,4,0,9,6,5] [] Required := by
  refine priced 9999 [(476,p 0x64c4a05a4e25261292912c518828c2),(1905,p 0x992940b1c318818c2),(952,p 0x2108)] ?_
  decide +kernel

theorem step100734 : Forces 13 101 11 [1,2,0,0,7,0,8,4,10,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step50116 : Forces 13 101 10 [1,2,0,0,7,0,8,4,0,9,6,5] [] Required := by
  refine splitGap ?_ step100730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100731⟩, step100732⟩, True.intro⟩, step100733⟩, True.intro⟩, True.intro⟩, step100734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22232 : Forces 13 101 9 [1,2,0,0,7,0,8,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step50111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50112⟩, step50113⟩, True.intro⟩, step50114⟩, True.intro⟩, True.intro⟩, step50115⟩, step50116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22233 : Forces 13 101 9 [1,2,0,0,7,0,0,4,8,0,6,5] [] Required := by
  refine priced 10000 [(270,p 0x32629231482a992628f34618830c2),(451,p 0x32629231482a992628d2c518828c2),(270,p 0x32629231482a990628d2c518828c2),(90,p 0xa52879a318a1c318818c2)] ?_
  decide +kernel

theorem step50117 : Forces 13 101 10 [1,2,0,0,7,0,0,4,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step50118 : Forces 13 101 10 [1,2,9,0,7,0,0,4,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100735 : Forces 13 101 11 [1,2,0,9,7,0,0,4,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step100736 : Forces 13 101 11 [1,2,10,9,7,0,0,4,0,8,6,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step100737 : Forces 13 101 11 [1,2,0,9,7,10,0,4,0,8,6,5] [] Required := by
  refine priced 33 [(2,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step100738 : Forces 13 101 11 [1,2,0,9,7,0,10,4,0,8,6,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step100739 : Forces 13 101 11 [1,2,0,9,7,0,0,4,10,8,6,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50119 : Forces 13 101 10 [1,2,0,9,7,0,0,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step100735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100736⟩, True.intro⟩, True.intro⟩, step100737⟩, step100738⟩, True.intro⟩, step100739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100740 : Forces 13 101 11 [1,2,0,0,7,9,0,4,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100741 : Forces 13 101 11 [1,2,10,0,7,9,0,4,0,8,6,5] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step253224 : Forces 13 101 13 [1,2,0,10,7,9,0,4,0,8,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step253225 : Forces 13 101 13 [1,2,12,10,7,9,0,4,0,8,6,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253226 : Forces 13 101 13 [1,2,0,10,7,9,12,4,0,8,6,5] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step253227 : Forces 13 101 13 [1,2,0,10,7,9,0,4,12,8,6,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step165901 : Forces 13 101 12 [1,2,0,10,7,9,0,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step253224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253226⟩, True.intro⟩, step253227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100742 : Forces 13 101 11 [1,2,0,10,7,9,0,4,0,8,6,5] [] Required := by
  refine advance 10 12 ?_ step165901
  decide +kernel

theorem step100743 : Forces 13 101 11 [1,2,0,0,7,9,10,4,0,8,6,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step100744 : Forces 13 101 11 [1,2,0,0,7,9,0,4,10,8,6,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50120 : Forces 13 101 10 [1,2,0,0,7,9,0,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step100740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100741⟩, step100742⟩, True.intro⟩, True.intro⟩, step100743⟩, True.intro⟩, step100744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100745 : Forces 13 101 11 [1,2,0,0,7,0,9,4,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step100746 : Forces 13 101 11 [1,2,10,0,7,0,9,4,0,8,6,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step253228 : Forces 13 101 13 [1,2,0,10,7,0,9,4,0,8,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step253229 : Forces 13 101 13 [1,2,12,10,7,0,9,4,0,8,6,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253230 : Forces 13 101 13 [1,2,0,10,7,12,9,4,0,8,6,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step253231 : Forces 13 101 13 [1,2,0,10,7,0,9,4,12,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step165902 : Forces 13 101 12 [1,2,0,10,7,0,9,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step253228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253229⟩, True.intro⟩, True.intro⟩, step253230⟩, True.intro⟩, True.intro⟩, step253231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100747 : Forces 13 101 11 [1,2,0,10,7,0,9,4,0,8,6,5] [] Required := by
  refine advance 10 12 ?_ step165902
  decide +kernel

theorem step100748 : Forces 13 101 11 [1,2,0,0,7,10,9,4,0,8,6,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step100749 : Forces 13 101 11 [1,2,0,0,7,0,9,4,10,8,6,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50121 : Forces 13 101 10 [1,2,0,0,7,0,9,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step100745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100746⟩, step100747⟩, True.intro⟩, step100748⟩, True.intro⟩, True.intro⟩, step100749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50122 : Forces 13 101 10 [1,2,0,0,7,0,0,4,9,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step22234 : Forces 13 101 9 [1,2,0,0,7,0,0,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step50117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50118⟩, step50119⟩, True.intro⟩, step50120⟩, step50121⟩, True.intro⟩, step50122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10424 : Forces 13 101 8 [1,2,0,0,7,0,0,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step22228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22229⟩, step22230⟩, True.intro⟩, step22231⟩, step22232⟩, True.intro⟩, step22233⟩, step22234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22235 : Forces 13 101 9 [1,2,0,0,0,7,0,4,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22236 : Forces 13 101 9 [1,2,8,0,0,7,0,4,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step50123 : Forces 13 101 10 [1,2,0,8,0,7,0,4,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50124 : Forces 13 101 10 [1,2,9,8,0,7,0,4,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50125 : Forces 13 101 10 [1,2,0,8,9,7,0,4,0,0,6,5] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step100750 : Forces 13 101 11 [1,2,0,8,0,7,9,4,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step100751 : Forces 13 101 11 [1,2,10,8,0,7,9,4,0,0,6,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step100752 : Forces 13 101 11 [1,2,0,8,10,7,9,4,0,0,6,5] [] Required := by
  refine priced 9997 [(476,p 0x32c98940a49c4a4c34618830c2),(476,p 0x32c98940949c4a4c2c518828c2),(953,p 0x5294)] ?_
  decide +kernel

theorem step100753 : Forces 13 101 11 [1,2,0,8,0,7,9,4,10,0,6,5] [] Required := by
  refine priced 10000 [(667,p 0x64c5245a9029472239482c518828c2),(666,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step100754 : Forces 13 101 11 [1,2,0,8,0,7,9,4,0,10,6,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step50126 : Forces 13 101 10 [1,2,0,8,0,7,9,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step100750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100751⟩, True.intro⟩, step100752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100753⟩, step100754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50127 : Forces 13 101 10 [1,2,0,8,0,7,0,4,9,0,6,5] [] Required := by
  refine priced 10000 [(769,p 0x19314918a41524e622394834518828c2),(385,p 0x192d4914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step100755 : Forces 13 101 11 [1,2,0,8,0,7,0,4,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100756 : Forces 13 101 11 [1,2,10,8,0,7,0,4,0,9,6,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step100757 : Forces 13 101 11 [1,2,0,8,10,7,0,4,0,9,6,5] [] Required := by
  refine priced 33 [(2,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step253232 : Forces 13 101 13 [1,2,0,8,0,7,10,4,0,9,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253233 : Forces 13 101 13 [1,2,12,8,0,7,10,4,0,9,6,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step253234 : Forces 13 101 13 [1,2,0,8,12,7,10,4,0,9,6,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step253235 : Forces 13 101 13 [1,2,0,8,0,7,10,4,12,9,6,5] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step165903 : Forces 13 101 12 [1,2,0,8,0,7,10,4,0,9,6,5] [] Required := by
  refine splitGap ?_ step253232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253233⟩, True.intro⟩, step253234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100758 : Forces 13 101 11 [1,2,0,8,0,7,10,4,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165903
  decide +kernel

theorem step100759 : Forces 13 101 11 [1,2,0,8,0,7,0,4,10,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50128 : Forces 13 101 10 [1,2,0,8,0,7,0,4,0,9,6,5] [] Required := by
  refine splitGap ?_ step100755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100756⟩, True.intro⟩, step100757⟩, True.intro⟩, step100758⟩, True.intro⟩, step100759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22237 : Forces 13 101 9 [1,2,0,8,0,7,0,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step50123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50124⟩, True.intro⟩, step50125⟩, True.intro⟩, step50126⟩, True.intro⟩, step50127⟩, step50128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50129 : Forces 13 101 10 [1,2,0,0,8,7,0,4,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step50130 : Forces 13 101 10 [1,2,9,0,8,7,0,4,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50131 : Forces 13 101 10 [1,2,0,9,8,7,0,4,0,0,6,5] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step50132 : Forces 13 101 10 [1,2,0,0,8,7,9,4,0,0,6,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step50133 : Forces 13 101 10 [1,2,0,0,8,7,0,4,9,0,6,5] [] Required := by
  refine priced 10001 [(241,p 0x19314918a41724e612729134618830c2),(723,p 0x19314918a41524e610728d2c518828c2),(120,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step50134 : Forces 13 101 10 [1,2,0,0,8,7,0,4,0,9,6,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step22238 : Forces 13 101 9 [1,2,0,0,8,7,0,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step50129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50130⟩, step50131⟩, True.intro⟩, True.intro⟩, step50132⟩, True.intro⟩, step50133⟩, step50134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50135 : Forces 13 101 10 [1,2,0,0,0,7,8,4,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step50136 : Forces 13 101 10 [1,2,9,0,0,7,8,4,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100760 : Forces 13 101 11 [1,2,0,9,0,7,8,4,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step100761 : Forces 13 101 11 [1,2,10,9,0,7,8,4,0,0,6,5] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step100762 : Forces 13 101 11 [1,2,0,9,10,7,8,4,0,0,6,5] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step100763 : Forces 13 101 11 [1,2,0,9,0,7,8,4,10,0,6,5] [] Required := by
  refine priced 10000 [(667,p 0x64c5245a9029472239482c518828c2),(666,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step349130 : Forces 13 101 14 [1,2,0,9,0,7,8,4,0,10,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349131 : Forces 13 101 14 [1,2,13,9,0,7,8,4,0,10,6,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step403976 : Forces 13 101 15 [1,2,0,9,13,7,8,4,0,10,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step403977 : Forces 13 101 15 [1,2,14,9,13,7,8,4,0,10,6,5] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step403978 : Forces 13 101 15 [1,2,0,9,13,7,8,4,14,10,6,5] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step349132 : Forces 13 101 14 [1,2,0,9,13,7,8,4,0,10,6,5] [] Required := by
  refine splitGap ?_ step403976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349133 : Forces 13 101 14 [1,2,0,9,0,7,8,4,13,10,6,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step253236 : Forces 13 101 13 [1,2,0,9,0,7,8,4,0,10,6,5] [] Required := by
  refine splitGap ?_ step349130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349131⟩, True.intro⟩, step349132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165904 : Forces 13 101 12 [1,2,0,9,0,7,8,4,0,10,6,5] [] Required := by
  refine advance 6 8 ?_ step253236
  decide +kernel

theorem step100764 : Forces 13 101 11 [1,2,0,9,0,7,8,4,0,10,6,5] [] Required := by
  refine advance 10 12 ?_ step165904
  decide +kernel

theorem step50137 : Forces 13 101 10 [1,2,0,9,0,7,8,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step100760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100761⟩, True.intro⟩, step100762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100763⟩, step100764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50138 : Forces 13 101 10 [1,2,0,0,9,7,8,4,0,0,6,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step50139 : Forces 13 101 10 [1,2,0,0,0,7,8,4,9,0,6,5] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step50140 : Forces 13 101 10 [1,2,0,0,0,7,8,4,0,9,6,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step22239 : Forces 13 101 9 [1,2,0,0,0,7,8,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step50135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50136⟩, step50137⟩, step50138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50139⟩, step50140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22240 : Forces 13 101 9 [1,2,0,0,0,7,0,4,8,0,6,5] [] Required := by
  refine priced 10001 [(133,p 0x32629231482e51cc4d134618830c2),(534,p 0x32629231482a49cc44d2c518828c2),(266,p 0x3262922d482649cc44d2c518828c2),(134,p 0x325a9229482649cc3cd24418820c2),(133,p 0xa52841ce2c91c318818c2)] ?_
  decide +kernel

theorem step50141 : Forces 13 101 10 [1,2,0,0,0,7,0,4,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50142 : Forces 13 101 10 [1,2,9,0,0,7,0,4,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100765 : Forces 13 101 11 [1,2,0,9,0,7,0,4,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100766 : Forces 13 101 11 [1,2,10,9,0,7,0,4,0,8,6,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step100767 : Forces 13 101 11 [1,2,0,9,10,7,0,4,0,8,6,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step100768 : Forces 13 101 11 [1,2,0,9,0,7,10,4,0,8,6,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step100769 : Forces 13 101 11 [1,2,0,9,0,7,0,4,10,8,6,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50143 : Forces 13 101 10 [1,2,0,9,0,7,0,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step100765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100766⟩, True.intro⟩, step100767⟩, True.intro⟩, step100768⟩, True.intro⟩, step100769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100770 : Forces 13 101 11 [1,2,0,0,9,7,0,4,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100771 : Forces 13 101 11 [1,2,10,0,9,7,0,4,0,8,6,5] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step100772 : Forces 13 101 11 [1,2,0,10,9,7,0,4,0,8,6,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step100773 : Forces 13 101 11 [1,2,0,0,9,7,10,4,0,8,6,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step100774 : Forces 13 101 11 [1,2,0,0,9,7,0,4,10,8,6,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50144 : Forces 13 101 10 [1,2,0,0,9,7,0,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step100770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100771⟩, step100772⟩, True.intro⟩, True.intro⟩, step100773⟩, True.intro⟩, step100774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100775 : Forces 13 101 11 [1,2,0,0,0,7,9,4,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step100776 : Forces 13 101 11 [1,2,10,0,0,7,9,4,0,8,6,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step253237 : Forces 13 101 13 [1,2,0,10,0,7,9,4,0,8,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253238 : Forces 13 101 13 [1,2,12,10,0,7,9,4,0,8,6,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253239 : Forces 13 101 13 [1,2,0,10,12,7,9,4,0,8,6,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step253240 : Forces 13 101 13 [1,2,0,10,0,7,9,4,12,8,6,5] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step165905 : Forces 13 101 12 [1,2,0,10,0,7,9,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step253237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253238⟩, True.intro⟩, step253239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100777 : Forces 13 101 11 [1,2,0,10,0,7,9,4,0,8,6,5] [] Required := by
  refine advance 10 12 ?_ step165905
  decide +kernel

theorem step100778 : Forces 13 101 11 [1,2,0,0,10,7,9,4,0,8,6,5] [] Required := by
  refine priced 9999 [(476,p 0x64c4a05a4e25261292912c518828c2),(1905,p 0x992940b1c318818c2),(952,p 0x2108)] ?_
  decide +kernel

theorem step100779 : Forces 13 101 11 [1,2,0,0,0,7,9,4,10,8,6,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50145 : Forces 13 101 10 [1,2,0,0,0,7,9,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step100775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100776⟩, step100777⟩, step100778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50146 : Forces 13 101 10 [1,2,0,0,0,7,0,4,9,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22241 : Forces 13 101 9 [1,2,0,0,0,7,0,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step50141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50142⟩, step50143⟩, step50144⟩, True.intro⟩, step50145⟩, True.intro⟩, step50146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10425 : Forces 13 101 8 [1,2,0,0,0,7,0,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step22235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22236⟩, step22237⟩, step22238⟩, True.intro⟩, step22239⟩, True.intro⟩, step22240⟩, step22241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10426 : Forces 13 101 8 [1,2,0,0,0,0,7,4,0,0,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step10427 : Forces 13 101 8 [1,2,0,0,0,0,0,4,7,0,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

end Pure13L101
