import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step14055 : Forces 13 101 8 [1,0,0,6,4,0,0,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca699062873105962882),(1,p 0xcb29a688e62863104922082),(1,p 0x6534d13c631438e1882)] ?_
  decide +kernel

theorem step65054 : Forces 13 101 10 [1,7,0,6,4,0,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step65055 : Forces 13 101 10 [1,7,9,6,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step65056 : Forces 13 101 10 [1,7,0,6,4,9,0,0,0,0,2,3] [] Required := by
  refine priced 50 [(2,p 0x32cb2992730839441c834518828c2),(3,p 0x32cae990730839439c834518828c2),(4,p 0x2e9a239ce),(2,p 0x94a439ce)] ?_
  decide +kernel

theorem step190585 : Forces 13 101 12 [1,7,0,6,4,0,9,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step190586 : Forces 13 101 12 [1,7,11,6,4,0,9,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step190587 : Forces 13 101 12 [1,7,0,6,4,11,9,0,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xcb2b928388418420a34518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step278405 : Forces 13 101 13 [1,7,0,6,4,0,9,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step278406 : Forces 13 101 13 [1,7,12,6,4,0,9,11,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step362691 : Forces 13 101 14 [1,7,0,6,4,12,9,11,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step362692 : Forces 13 101 14 [1,7,13,6,4,12,9,11,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step410968 : Forces 13 101 15 [1,7,0,6,4,12,9,11,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410969 : Forces 13 101 15 [1,7,14,6,4,12,9,11,13,0,2,3] [] Required := by
  refine collision 2 5 7 9 24 ?_
  decide +kernel

theorem step410970 : Forces 13 101 15 [1,7,0,6,4,12,9,11,13,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step362693 : Forces 13 101 14 [1,7,0,6,4,12,9,11,13,0,2,3] [] Required := by
  refine splitGap ?_ step410968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410971 : Forces 13 101 15 [1,7,0,6,4,12,9,11,0,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step410972 : Forces 13 101 15 [1,7,14,6,4,12,9,11,0,13,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step410973 : Forces 13 101 15 [1,7,0,6,4,12,9,11,14,13,2,3] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step362694 : Forces 13 101 14 [1,7,0,6,4,12,9,11,0,13,2,3] [] Required := by
  refine splitGap ?_ step410971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278407 : Forces 13 101 13 [1,7,0,6,4,12,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step362691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362693⟩, step362694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362695 : Forces 13 101 14 [1,7,0,6,4,0,9,11,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step362696 : Forces 13 101 14 [1,7,13,6,4,0,9,11,12,0,2,3] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step362697 : Forces 13 101 14 [1,7,0,6,4,13,9,11,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step410974 : Forces 13 101 15 [1,7,0,6,4,0,9,11,12,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410975 : Forces 13 101 15 [1,7,14,6,4,0,9,11,12,13,2,3] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step410976 : Forces 13 101 15 [1,7,0,6,4,14,9,11,12,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step362698 : Forces 13 101 14 [1,7,0,6,4,0,9,11,12,13,2,3] [] Required := by
  refine splitGap ?_ step410974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410975⟩, True.intro⟩, True.intro⟩, step410976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278408 : Forces 13 101 13 [1,7,0,6,4,0,9,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step362695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362696⟩, True.intro⟩, True.intro⟩, step362697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362699 : Forces 13 101 14 [1,7,0,6,4,0,9,11,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step362700 : Forces 13 101 14 [1,7,13,6,4,0,9,11,0,12,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step362701 : Forces 13 101 14 [1,7,0,6,4,13,9,11,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step435323 : Forces 13 101 16 [1,7,0,6,4,0,9,11,13,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435324 : Forces 13 101 16 [1,7,15,6,4,0,9,11,13,12,2,3] [] Required := by
  refine collision 2 5 8 10 25 ?_
  decide +kernel

theorem step435325 : Forces 13 101 16 [1,7,0,6,4,15,9,11,13,12,2,3] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step410977 : Forces 13 101 15 [1,7,0,6,4,0,9,11,13,12,2,3] [] Required := by
  refine splitGap ?_ step435323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435324⟩, True.intro⟩, True.intro⟩, step435325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362702 : Forces 13 101 14 [1,7,0,6,4,0,9,11,13,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410977
  decide +kernel

theorem step278409 : Forces 13 101 13 [1,7,0,6,4,0,9,11,0,12,2,3] [] Required := by
  refine splitGap ?_ step362699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362700⟩, True.intro⟩, True.intro⟩, step362701⟩, True.intro⟩, True.intro⟩, step362702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190588 : Forces 13 101 12 [1,7,0,6,4,0,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step278405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278406⟩, True.intro⟩, True.intro⟩, step278407⟩, True.intro⟩, True.intro⟩, step278408⟩, step278409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278410 : Forces 13 101 13 [1,7,0,6,4,0,9,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step278411 : Forces 13 101 13 [1,7,12,6,4,0,9,0,11,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step362703 : Forces 13 101 14 [1,7,0,6,4,12,9,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362704 : Forces 13 101 14 [1,7,13,6,4,12,9,0,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step362705 : Forces 13 101 14 [1,7,0,6,4,12,9,13,11,0,2,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step410978 : Forces 13 101 15 [1,7,0,6,4,12,9,0,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step410979 : Forces 13 101 15 [1,7,14,6,4,12,9,0,11,13,2,3] [] Required := by
  refine collision 2 5 8 10 24 ?_
  decide +kernel

theorem step410980 : Forces 13 101 15 [1,7,0,6,4,12,9,14,11,13,2,3] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step362706 : Forces 13 101 14 [1,7,0,6,4,12,9,0,11,13,2,3] [] Required := by
  refine splitGap ?_ step410978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278412 : Forces 13 101 13 [1,7,0,6,4,12,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step362703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362705⟩, True.intro⟩, step362706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362707 : Forces 13 101 14 [1,7,0,6,4,0,9,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step362708 : Forces 13 101 14 [1,7,13,6,4,0,9,12,11,0,2,3] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step362709 : Forces 13 101 14 [1,7,0,6,4,13,9,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step410981 : Forces 13 101 15 [1,7,0,6,4,0,9,12,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410982 : Forces 13 101 15 [1,7,14,6,4,0,9,12,11,13,2,3] [] Required := by
  refine collision 2 5 8 10 24 ?_
  decide +kernel

theorem step410983 : Forces 13 101 15 [1,7,0,6,4,14,9,12,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step362710 : Forces 13 101 14 [1,7,0,6,4,0,9,12,11,13,2,3] [] Required := by
  refine splitGap ?_ step410981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410982⟩, True.intro⟩, True.intro⟩, step410983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278413 : Forces 13 101 13 [1,7,0,6,4,0,9,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step362707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362708⟩, True.intro⟩, True.intro⟩, step362709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278414 : Forces 13 101 13 [1,7,0,6,4,0,9,0,11,12,2,3] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step190589 : Forces 13 101 12 [1,7,0,6,4,0,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step278410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278411⟩, True.intro⟩, True.intro⟩, step278412⟩, True.intro⟩, step278413⟩, True.intro⟩, step278414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190590 : Forces 13 101 12 [1,7,0,6,4,0,9,0,0,11,2,3] [] Required := by
  refine priced 11 [(1,p 0xcae4a0e448314398834518828c2),(1,p 0x26421034631418c6),(2,p 0x264210)] ?_
  decide +kernel

theorem step119787 : Forces 13 101 11 [1,7,0,6,4,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190586⟩, True.intro⟩, True.intro⟩, step190587⟩, True.intro⟩, step190588⟩, step190589⟩, step190590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65057 : Forces 13 101 10 [1,7,0,6,4,0,9,0,0,0,2,3] [] Required := by
  refine advance 3 5 ?_ step119787
  decide +kernel

theorem step65058 : Forces 13 101 10 [1,7,0,6,4,0,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x32c989413448314418834518828c2),(527,p 0x32c98941344831439882c518828c2),(526,p 0x1525291e318c),(526,p 0x39ce)] ?_
  decide +kernel

theorem step65059 : Forces 13 101 10 [1,7,0,6,4,0,0,0,9,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x326292653448314398834518828c2),(1,p 0xa52889e318c),(1,p 0x39ce)] ?_
  decide +kernel

theorem step65060 : Forces 13 101 10 [1,7,0,6,4,0,0,0,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x195d344731439882c518828c2),(1,p 0x9a279a318a)] ?_
  decide +kernel

theorem step30705 : Forces 13 101 9 [1,7,0,6,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65055⟩, True.intro⟩, True.intro⟩, step65056⟩, step65057⟩, step65058⟩, step65059⟩, step65060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14056 : Forces 13 101 8 [1,7,0,6,4,0,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step30705
  decide +kernel

theorem step14057 : Forces 13 101 8 [1,0,7,6,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(57,p 0x6596574c8314418820c3162882),(28,p 0x659657448314418820c3162882),(455,p 0x659653448314418820c3162882),(85,p 0x65965344831439881cc3162882),(57,p 0x32cb29a2418a1cc4162882),(113,p 0x32ca69a2398a18c4162882),(341,p 0x196534cf18c5162882),(114,p 0x196534cf18c5122082),(57,p 0x195d344d18c50e1882)] ?_
  decide +kernel

theorem step14058 : Forces 13 101 8 [1,0,0,6,4,7,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(110,p 0x65965724e612728939079a3082),(659,p 0x65965324e610728839069a3082),(660,p 0x194d13c739838a1082),(439,p 0x174d11ce70a1082),(55,p 0x25290a1082)] ?_
  decide +kernel

theorem step30706 : Forces 13 101 9 [1,0,0,6,4,0,7,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step190591 : Forces 13 101 12 [1,8,0,6,4,0,7,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step190592 : Forces 13 101 12 [1,8,11,6,4,0,7,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step278415 : Forces 13 101 13 [1,8,0,6,4,11,7,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step278416 : Forces 13 101 13 [1,8,12,6,4,11,7,0,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step278417 : Forces 13 101 13 [1,8,0,6,4,11,7,12,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1964b4a04a4e34518828c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step362711 : Forces 13 101 14 [1,8,0,6,4,11,7,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362712 : Forces 13 101 14 [1,8,13,6,4,11,7,0,12,0,2,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step410984 : Forces 13 101 15 [1,8,0,6,4,11,7,13,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410985 : Forces 13 101 15 [1,8,14,6,4,11,7,13,12,0,2,3] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step410986 : Forces 13 101 15 [1,8,0,6,4,11,7,13,12,14,2,3] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step362713 : Forces 13 101 14 [1,8,0,6,4,11,7,13,12,0,2,3] [] Required := by
  refine splitGap ?_ step410984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362714 : Forces 13 101 14 [1,8,0,6,4,11,7,0,12,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step278418 : Forces 13 101 13 [1,8,0,6,4,11,7,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step362711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362713⟩, True.intro⟩, step362714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278419 : Forces 13 101 13 [1,8,0,6,4,11,7,0,0,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x329928388418420a34518828c2),(4,p 0x264210)] ?_
  decide +kernel

theorem step190593 : Forces 13 101 12 [1,8,0,6,4,11,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step278415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278417⟩, step278418⟩, step278419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278420 : Forces 13 101 13 [1,8,0,6,4,0,7,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step278421 : Forces 13 101 13 [1,8,12,6,4,0,7,11,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step362715 : Forces 13 101 14 [1,8,0,6,4,12,7,11,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step362716 : Forces 13 101 14 [1,8,13,6,4,12,7,11,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step362717 : Forces 13 101 14 [1,8,0,6,4,12,7,11,13,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step362718 : Forces 13 101 14 [1,8,0,6,4,12,7,11,0,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step278422 : Forces 13 101 13 [1,8,0,6,4,12,7,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step362715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362717⟩, step362718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362719 : Forces 13 101 14 [1,8,0,6,4,0,7,11,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step362720 : Forces 13 101 14 [1,8,13,6,4,0,7,11,12,0,2,3] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step362721 : Forces 13 101 14 [1,8,0,6,4,13,7,11,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step362722 : Forces 13 101 14 [1,8,0,6,4,0,7,11,12,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step278423 : Forces 13 101 13 [1,8,0,6,4,0,7,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step362719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362720⟩, True.intro⟩, True.intro⟩, step362721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362723 : Forces 13 101 14 [1,8,0,6,4,0,7,11,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step362724 : Forces 13 101 14 [1,8,13,6,4,0,7,11,0,12,2,3] [] Required := by
  refine priced 8 [(1,p 0x64a4a04a4e4483143988)] ?_
  decide +kernel

theorem step362725 : Forces 13 101 14 [1,8,0,6,4,13,7,11,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step435326 : Forces 13 101 16 [1,8,0,6,4,0,7,11,13,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435327 : Forces 13 101 16 [1,8,15,6,4,0,7,11,13,12,2,3] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step435328 : Forces 13 101 16 [1,8,0,6,4,15,7,11,13,12,2,3] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step410987 : Forces 13 101 15 [1,8,0,6,4,0,7,11,13,12,2,3] [] Required := by
  refine splitGap ?_ step435326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435327⟩, True.intro⟩, True.intro⟩, step435328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362726 : Forces 13 101 14 [1,8,0,6,4,0,7,11,13,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410987
  decide +kernel

theorem step278424 : Forces 13 101 13 [1,8,0,6,4,0,7,11,0,12,2,3] [] Required := by
  refine splitGap ?_ step362723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362724⟩, True.intro⟩, True.intro⟩, step362725⟩, True.intro⟩, True.intro⟩, step362726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190594 : Forces 13 101 12 [1,8,0,6,4,0,7,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step278420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278421⟩, True.intro⟩, True.intro⟩, step278422⟩, True.intro⟩, True.intro⟩, step278423⟩, step278424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278425 : Forces 13 101 13 [1,8,0,6,4,0,7,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step278426 : Forces 13 101 13 [1,8,12,6,4,0,7,0,11,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step362727 : Forces 13 101 14 [1,8,0,6,4,12,7,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362728 : Forces 13 101 14 [1,8,13,6,4,12,7,0,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step410988 : Forces 13 101 15 [1,8,0,6,4,12,7,13,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410989 : Forces 13 101 15 [1,8,14,6,4,12,7,13,11,0,2,3] [] Required := by
  refine collision 2 5 7 9 24 ?_
  decide +kernel

theorem step410990 : Forces 13 101 15 [1,8,0,6,4,12,7,13,11,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362729 : Forces 13 101 14 [1,8,0,6,4,12,7,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step410988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362730 : Forces 13 101 14 [1,8,0,6,4,12,7,0,11,13,2,3] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step278427 : Forces 13 101 13 [1,8,0,6,4,12,7,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step362727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362729⟩, True.intro⟩, step362730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362731 : Forces 13 101 14 [1,8,0,6,4,0,7,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step362732 : Forces 13 101 14 [1,8,13,6,4,0,7,12,11,0,2,3] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step362733 : Forces 13 101 14 [1,8,0,6,4,13,7,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step410991 : Forces 13 101 15 [1,8,0,6,4,0,7,12,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410992 : Forces 13 101 15 [1,8,14,6,4,0,7,12,11,13,2,3] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step410993 : Forces 13 101 15 [1,8,0,6,4,14,7,12,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step362734 : Forces 13 101 14 [1,8,0,6,4,0,7,12,11,13,2,3] [] Required := by
  refine splitGap ?_ step410991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410992⟩, True.intro⟩, True.intro⟩, step410993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278428 : Forces 13 101 13 [1,8,0,6,4,0,7,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step362731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362732⟩, True.intro⟩, True.intro⟩, step362733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362735 : Forces 13 101 14 [1,8,0,6,4,0,7,0,11,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step362736 : Forces 13 101 14 [1,8,13,6,4,0,7,0,11,12,2,3] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step362737 : Forces 13 101 14 [1,8,0,6,4,13,7,0,11,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step435329 : Forces 13 101 16 [1,8,0,6,4,0,7,13,11,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435330 : Forces 13 101 16 [1,8,15,6,4,0,7,13,11,12,2,3] [] Required := by
  refine collision 2 5 8 11 25 ?_
  decide +kernel

theorem step435331 : Forces 13 101 16 [1,8,0,6,4,15,7,13,11,12,2,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step410994 : Forces 13 101 15 [1,8,0,6,4,0,7,13,11,12,2,3] [] Required := by
  refine splitGap ?_ step435329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435330⟩, True.intro⟩, True.intro⟩, step435331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362738 : Forces 13 101 14 [1,8,0,6,4,0,7,13,11,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410994
  decide +kernel

theorem step278429 : Forces 13 101 13 [1,8,0,6,4,0,7,0,11,12,2,3] [] Required := by
  refine splitGap ?_ step362735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362736⟩, True.intro⟩, True.intro⟩, step362737⟩, True.intro⟩, step362738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190595 : Forces 13 101 12 [1,8,0,6,4,0,7,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step278425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278426⟩, True.intro⟩, True.intro⟩, step278427⟩, True.intro⟩, step278428⟩, True.intro⟩, step278429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278430 : Forces 13 101 13 [1,8,0,6,4,0,7,0,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step278431 : Forces 13 101 13 [1,8,12,6,4,0,7,0,0,11,2,3] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step278432 : Forces 13 101 13 [1,8,0,6,4,12,7,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step410995 : Forces 13 101 15 [1,8,0,6,4,0,7,12,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step410996 : Forces 13 101 15 [1,8,14,6,4,0,7,12,0,11,2,3] [] Required := by
  refine priced 7 [(1,p 0x64a4a04a4e4473143988)] ?_
  decide +kernel

theorem step435332 : Forces 13 101 16 [1,8,0,6,4,14,7,12,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435333 : Forces 13 101 16 [1,8,15,6,4,14,7,12,0,11,2,3] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step435334 : Forces 13 101 16 [1,8,0,6,4,14,7,12,15,11,2,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step410997 : Forces 13 101 15 [1,8,0,6,4,14,7,12,0,11,2,3] [] Required := by
  refine splitGap ?_ step435332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435335 : Forces 13 101 16 [1,8,0,6,4,0,7,12,14,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435336 : Forces 13 101 16 [1,8,15,6,4,0,7,12,14,11,2,3] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step435337 : Forces 13 101 16 [1,8,0,6,4,15,7,12,14,11,2,3] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step410998 : Forces 13 101 15 [1,8,0,6,4,0,7,12,14,11,2,3] [] Required := by
  refine splitGap ?_ step435335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435336⟩, True.intro⟩, True.intro⟩, step435337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362739 : Forces 13 101 14 [1,8,0,6,4,0,7,12,0,11,2,3] [] Required := by
  refine splitGap ?_ step410995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410996⟩, True.intro⟩, True.intro⟩, step410997⟩, True.intro⟩, True.intro⟩, step410998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278433 : Forces 13 101 13 [1,8,0,6,4,0,7,12,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362739
  decide +kernel

theorem step410999 : Forces 13 101 15 [1,8,0,6,4,0,7,0,12,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step411000 : Forces 13 101 15 [1,8,14,6,4,0,7,0,12,11,2,3] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step411001 : Forces 13 101 15 [1,8,0,6,4,14,7,0,12,11,2,3] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step435338 : Forces 13 101 16 [1,8,0,6,4,0,7,14,12,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435339 : Forces 13 101 16 [1,8,15,6,4,0,7,14,12,11,2,3] [] Required := by
  refine collision 2 5 8 11 25 ?_
  decide +kernel

theorem step435340 : Forces 13 101 16 [1,8,0,6,4,15,7,14,12,11,2,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step411002 : Forces 13 101 15 [1,8,0,6,4,0,7,14,12,11,2,3] [] Required := by
  refine splitGap ?_ step435338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435339⟩, True.intro⟩, True.intro⟩, step435340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362740 : Forces 13 101 14 [1,8,0,6,4,0,7,0,12,11,2,3] [] Required := by
  refine splitGap ?_ step410999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411000⟩, True.intro⟩, True.intro⟩, step411001⟩, True.intro⟩, step411002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278434 : Forces 13 101 13 [1,8,0,6,4,0,7,0,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362740
  decide +kernel

theorem step190596 : Forces 13 101 12 [1,8,0,6,4,0,7,0,0,11,2,3] [] Required := by
  refine splitGap ?_ step278430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278431⟩, True.intro⟩, True.intro⟩, step278432⟩, True.intro⟩, step278433⟩, step278434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119788 : Forces 13 101 11 [1,8,0,6,4,0,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190592⟩, True.intro⟩, True.intro⟩, step190593⟩, True.intro⟩, step190594⟩, step190595⟩, step190596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65061 : Forces 13 101 10 [1,8,0,6,4,0,7,0,0,0,2,3] [] Required := by
  refine advance 3 5 ?_ step119788
  decide +kernel

theorem step30707 : Forces 13 101 9 [1,8,0,6,4,0,7,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65061
  decide +kernel

theorem step30708 : Forces 13 101 9 [1,0,8,6,4,0,7,0,0,0,2,3] [] Required := by
  refine priced 5001 [(48,p 0x32cb2620e44831439881cc3162882),(481,p 0x32cae4a0e448314398818c3162882),(192,p 0x329a6420e18c60e1882)] ?_
  decide +kernel

theorem step30709 : Forces 13 101 9 [1,0,0,6,4,8,7,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step30710 : Forces 13 101 9 [1,0,0,6,4,0,7,8,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step65062 : Forces 13 101 10 [1,0,0,6,4,0,7,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step65063 : Forces 13 101 10 [1,9,0,6,4,0,7,0,8,0,2,3] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step65064 : Forces 13 101 10 [1,0,9,6,4,0,7,0,8,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step65065 : Forces 13 101 10 [1,0,0,6,4,9,7,0,8,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step65066 : Forces 13 101 10 [1,0,0,6,4,0,7,9,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step65067 : Forces 13 101 10 [1,0,0,6,4,0,7,0,8,9,2,3] [] Required := by
  refine priced 7 [(1,p 0x5c941c88e62873105922082)] ?_
  decide +kernel

theorem step30711 : Forces 13 101 9 [1,0,0,6,4,0,7,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step65062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65063⟩, step65064⟩, True.intro⟩, True.intro⟩, step65065⟩, True.intro⟩, step65066⟩, True.intro⟩, step65067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30712 : Forces 13 101 9 [1,0,0,6,4,0,7,0,0,8,2,3] [] Required := by
  refine collision 3 5 9 11 10 ?_
  decide +kernel

theorem step14059 : Forces 13 101 8 [1,0,0,6,4,0,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30707⟩, step30708⟩, True.intro⟩, True.intro⟩, step30709⟩, True.intro⟩, step30710⟩, step30711⟩, step30712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14060 : Forces 13 101 8 [1,0,0,6,4,0,0,7,0,0,2,3] [] Required := by
  refine priced 9999 [(202,p 0x65931283299062883106962882),(572,p 0x65931282689062883106962882),(202,p 0x65931282689062883105962882),(34,p 0x65931282688e62863105962882),(34,p 0x324a5244631848a1082),(33,p 0xc92948839c48a1082),(34,p 0x324a5220e70a1082)] ?_
  decide +kernel

theorem step30713 : Forces 13 101 9 [1,0,0,6,4,0,0,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca699062873105962882),(1,p 0x64c5249a688e62863104922082),(1,p 0x62944d13c631438e1882)] ?_
  decide +kernel

theorem step30714 : Forces 13 101 9 [1,8,0,6,4,0,0,0,7,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x326292653448314398834518828c2),(1,p 0xa52889e318c),(1,p 0x39ce)] ?_
  decide +kernel

theorem step30715 : Forces 13 101 9 [1,0,8,6,4,0,0,0,7,0,2,3] [] Required := by
  refine priced 10002 [(635,p 0x193149329a6418a1cc4162882),(159,p 0x193149269a2398a18c4162882),(396,p 0x193149269a2398a18c4122082),(159,p 0x1931492699e398a18c4122082),(80,p 0x4d118c60e1882)] ?_
  decide +kernel

theorem step30716 : Forces 13 101 9 [1,0,0,6,4,8,0,0,7,0,2,3] [] Required := by
  refine priced 10002 [(864,p 0x32629265324e61072873906962882),(124,p 0x3262924d320e60e72873905922082),(247,p 0x1931492688e730739448a1082),(370,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step30717 : Forces 13 101 9 [1,0,0,6,4,0,8,0,7,0,2,3] [] Required := by
  refine priced 10000 [(571,p 0x32629264a41c99062873106962882),(286,p 0x32629264941c89062873106962882),(286,p 0x3262924c941c78e628731058e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step30718 : Forces 13 101 9 [1,0,0,6,4,0,0,8,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step30719 : Forces 13 101 9 [1,0,0,6,4,0,0,0,7,8,2,3] [] Required := by
  refine collision 3 5 9 11 10 ?_
  decide +kernel

theorem step14061 : Forces 13 101 8 [1,0,0,6,4,0,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step30713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30714⟩, step30715⟩, True.intro⟩, True.intro⟩, step30716⟩, step30717⟩, step30718⟩, True.intro⟩, step30719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14062 : Forces 13 101 8 [1,0,0,6,4,0,0,0,0,7,2,3] [] Required := by
  refine priced 9998 [(204,p 0x32caa89062883106962882),(102,p 0x32caa89062873106962882),(306,p 0x32caa89062873105962882),(204,p 0x32ba689062873105962882),(102,p 0x329a289062873105962882),(204,p 0x329a288e62873105922082),(715,p 0x1344f18c60a1082)] ?_
  decide +kernel

theorem step6726 : Forces 13 101 7 [1,0,0,6,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step14055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14056⟩, step14057⟩, True.intro⟩, True.intro⟩, step14058⟩, step14059⟩, step14060⟩, step14061⟩, step14062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14063 : Forces 13 101 8 [1,0,0,0,4,6,0,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc20e51e5962882),(1,p 0xcb29a641cc1ce51a4922082),(1,p 0x6534d11ce61638e1882)] ?_
  decide +kernel

end Pure13L101
