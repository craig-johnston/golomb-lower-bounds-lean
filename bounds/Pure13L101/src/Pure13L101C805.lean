import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step67757 : Forces 13 101 10 [1,3,0,5,0,0,7,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step67758 : Forces 13 101 10 [1,3,9,5,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step123920 : Forces 13 101 11 [1,3,0,5,9,0,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123921 : Forces 13 101 11 [1,3,10,5,9,0,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step197699 : Forces 13 101 12 [1,3,0,5,9,10,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step197700 : Forces 13 101 12 [1,3,11,5,9,10,7,0,0,0,6,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step287111 : Forces 13 101 13 [1,3,0,5,9,10,7,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287112 : Forces 13 101 13 [1,3,12,5,9,10,7,11,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step367388 : Forces 13 101 14 [1,3,0,5,9,10,7,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367389 : Forces 13 101 14 [1,3,13,5,9,10,7,11,12,0,6,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step367390 : Forces 13 101 14 [1,3,0,5,9,10,7,11,12,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step287113 : Forces 13 101 13 [1,3,0,5,9,10,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step367388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287114 : Forces 13 101 13 [1,3,0,5,9,10,7,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step197701 : Forces 13 101 12 [1,3,0,5,9,10,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step287111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287113⟩, step287114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287115 : Forces 13 101 13 [1,3,0,5,9,10,7,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287116 : Forces 13 101 13 [1,3,12,5,9,10,7,0,11,0,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step287117 : Forces 13 101 13 [1,3,0,5,9,10,7,12,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step287118 : Forces 13 101 13 [1,3,0,5,9,10,7,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step197702 : Forces 13 101 12 [1,3,0,5,9,10,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step287115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287117⟩, True.intro⟩, step287118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197703 : Forces 13 101 12 [1,3,0,5,9,10,7,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step123922 : Forces 13 101 11 [1,3,0,5,9,10,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step197699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197701⟩, step197702⟩, step197703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197704 : Forces 13 101 12 [1,3,0,5,9,0,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step197705 : Forces 13 101 12 [1,3,11,5,9,0,7,10,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step287119 : Forces 13 101 13 [1,3,0,5,9,11,7,10,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287120 : Forces 13 101 13 [1,3,12,5,9,11,7,10,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step367391 : Forces 13 101 14 [1,3,0,5,9,11,7,10,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367392 : Forces 13 101 14 [1,3,13,5,9,11,7,10,12,0,6,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step367393 : Forces 13 101 14 [1,3,0,5,9,11,7,10,12,13,6,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step287121 : Forces 13 101 13 [1,3,0,5,9,11,7,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step367391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287122 : Forces 13 101 13 [1,3,0,5,9,11,7,10,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step197706 : Forces 13 101 12 [1,3,0,5,9,11,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step287119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287121⟩, step287122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287123 : Forces 13 101 13 [1,3,0,5,9,0,7,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287124 : Forces 13 101 13 [1,3,12,5,9,0,7,10,11,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step287125 : Forces 13 101 13 [1,3,0,5,9,12,7,10,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step367394 : Forces 13 101 14 [1,3,0,5,9,0,7,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step367395 : Forces 13 101 14 [1,3,13,5,9,0,7,10,11,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step367396 : Forces 13 101 14 [1,3,0,5,9,13,7,10,11,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step287126 : Forces 13 101 13 [1,3,0,5,9,0,7,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step367394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367395⟩, True.intro⟩, True.intro⟩, step367396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197707 : Forces 13 101 12 [1,3,0,5,9,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step287123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287124⟩, True.intro⟩, True.intro⟩, step287125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197708 : Forces 13 101 12 [1,3,0,5,9,0,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step123923 : Forces 13 101 11 [1,3,0,5,9,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step197704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197705⟩, True.intro⟩, True.intro⟩, step197706⟩, True.intro⟩, True.intro⟩, step197707⟩, step197708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197709 : Forces 13 101 12 [1,3,0,5,9,0,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197710 : Forces 13 101 12 [1,3,11,5,9,0,7,0,10,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step287127 : Forces 13 101 13 [1,3,0,5,9,11,7,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287128 : Forces 13 101 13 [1,3,12,5,9,11,7,0,10,0,6,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step367397 : Forces 13 101 14 [1,3,0,5,9,11,7,12,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367398 : Forces 13 101 14 [1,3,13,5,9,11,7,12,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step367399 : Forces 13 101 14 [1,3,0,5,9,11,7,12,10,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step287129 : Forces 13 101 13 [1,3,0,5,9,11,7,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step367397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287130 : Forces 13 101 13 [1,3,0,5,9,11,7,0,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step197711 : Forces 13 101 12 [1,3,0,5,9,11,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step287127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287129⟩, True.intro⟩, step287130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287131 : Forces 13 101 13 [1,3,0,5,9,0,7,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287132 : Forces 13 101 13 [1,3,12,5,9,0,7,11,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step287133 : Forces 13 101 13 [1,3,0,5,9,12,7,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step287134 : Forces 13 101 13 [1,3,0,5,9,0,7,11,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step197712 : Forces 13 101 12 [1,3,0,5,9,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step287131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287132⟩, True.intro⟩, True.intro⟩, step287133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287135 : Forces 13 101 13 [1,3,0,5,9,0,7,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287136 : Forces 13 101 13 [1,3,12,5,9,0,7,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step287137 : Forces 13 101 13 [1,3,0,5,9,12,7,0,10,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step287138 : Forces 13 101 13 [1,3,0,5,9,0,7,12,10,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step197713 : Forces 13 101 12 [1,3,0,5,9,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step287135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287136⟩, True.intro⟩, True.intro⟩, step287137⟩, True.intro⟩, step287138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123924 : Forces 13 101 11 [1,3,0,5,9,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step197709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197710⟩, True.intro⟩, True.intro⟩, step197711⟩, True.intro⟩, step197712⟩, True.intro⟩, step197713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197714 : Forces 13 101 12 [1,3,0,5,9,0,7,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197715 : Forces 13 101 12 [1,3,11,5,9,0,7,0,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197716 : Forces 13 101 12 [1,3,0,5,9,11,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step197717 : Forces 13 101 12 [1,3,0,5,9,0,7,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step287139 : Forces 13 101 13 [1,3,0,5,9,0,7,0,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287140 : Forces 13 101 13 [1,3,12,5,9,0,7,0,11,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step287141 : Forces 13 101 13 [1,3,0,5,9,12,7,0,11,10,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step367400 : Forces 13 101 14 [1,3,0,5,9,0,7,12,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step367401 : Forces 13 101 14 [1,3,13,5,9,0,7,12,11,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step367402 : Forces 13 101 14 [1,3,0,5,9,13,7,12,11,10,6,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step287142 : Forces 13 101 13 [1,3,0,5,9,0,7,12,11,10,6,2] [] Required := by
  refine splitGap ?_ step367400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367401⟩, True.intro⟩, True.intro⟩, step367402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197718 : Forces 13 101 12 [1,3,0,5,9,0,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step287139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287140⟩, True.intro⟩, True.intro⟩, step287141⟩, True.intro⟩, step287142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123925 : Forces 13 101 11 [1,3,0,5,9,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step197714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197715⟩, True.intro⟩, True.intro⟩, step197716⟩, True.intro⟩, step197717⟩, step197718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67759 : Forces 13 101 10 [1,3,0,5,9,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step123920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123921⟩, True.intro⟩, True.intro⟩, step123922⟩, True.intro⟩, step123923⟩, step123924⟩, step123925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123926 : Forces 13 101 11 [1,3,0,5,0,9,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step123927 : Forces 13 101 11 [1,3,10,5,0,9,7,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step197719 : Forces 13 101 12 [1,3,0,5,10,9,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step197720 : Forces 13 101 12 [1,3,11,5,10,9,7,0,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step287143 : Forces 13 101 13 [1,3,0,5,10,9,7,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287144 : Forces 13 101 13 [1,3,12,5,10,9,7,11,0,0,6,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step367403 : Forces 13 101 14 [1,3,0,5,10,9,7,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367404 : Forces 13 101 14 [1,3,13,5,10,9,7,11,12,0,6,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step367405 : Forces 13 101 14 [1,3,0,5,10,9,7,11,12,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step287145 : Forces 13 101 13 [1,3,0,5,10,9,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step367403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287146 : Forces 13 101 13 [1,3,0,5,10,9,7,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step197721 : Forces 13 101 12 [1,3,0,5,10,9,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step287143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287145⟩, step287146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287147 : Forces 13 101 13 [1,3,0,5,10,9,7,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287148 : Forces 13 101 13 [1,3,12,5,10,9,7,0,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step287149 : Forces 13 101 13 [1,3,0,5,10,9,7,12,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step287150 : Forces 13 101 13 [1,3,0,5,10,9,7,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step197722 : Forces 13 101 12 [1,3,0,5,10,9,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step287147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287149⟩, True.intro⟩, step287150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197723 : Forces 13 101 12 [1,3,0,5,10,9,7,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step123928 : Forces 13 101 11 [1,3,0,5,10,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step197719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197721⟩, step197722⟩, step197723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197724 : Forces 13 101 12 [1,3,0,5,0,9,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step197725 : Forces 13 101 12 [1,3,11,5,0,9,7,10,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step197726 : Forces 13 101 12 [1,3,0,5,11,9,7,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step287151 : Forces 13 101 13 [1,3,0,5,0,9,7,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287152 : Forces 13 101 13 [1,3,12,5,0,9,7,10,11,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step287153 : Forces 13 101 13 [1,3,0,5,12,9,7,10,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step367406 : Forces 13 101 14 [1,3,0,5,0,9,7,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step367407 : Forces 13 101 14 [1,3,13,5,0,9,7,10,11,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step367408 : Forces 13 101 14 [1,3,0,5,13,9,7,10,11,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step287154 : Forces 13 101 13 [1,3,0,5,0,9,7,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step367406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367407⟩, True.intro⟩, step367408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197727 : Forces 13 101 12 [1,3,0,5,0,9,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step287151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287152⟩, True.intro⟩, step287153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197728 : Forces 13 101 12 [1,3,0,5,0,9,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step123929 : Forces 13 101 11 [1,3,0,5,0,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step197724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197725⟩, True.intro⟩, step197726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197727⟩, step197728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197729 : Forces 13 101 12 [1,3,0,5,0,9,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step197730 : Forces 13 101 12 [1,3,11,5,0,9,7,0,10,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step197731 : Forces 13 101 12 [1,3,0,5,11,9,7,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step287155 : Forces 13 101 13 [1,3,0,5,0,9,7,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287156 : Forces 13 101 13 [1,3,12,5,0,9,7,11,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step287157 : Forces 13 101 13 [1,3,0,5,12,9,7,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step287158 : Forces 13 101 13 [1,3,0,5,0,9,7,11,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step197732 : Forces 13 101 12 [1,3,0,5,0,9,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step287155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287156⟩, True.intro⟩, step287157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287159 : Forces 13 101 13 [1,3,0,5,0,9,7,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step287160 : Forces 13 101 13 [1,3,12,5,0,9,7,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step287161 : Forces 13 101 13 [1,3,0,5,12,9,7,0,10,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step287162 : Forces 13 101 13 [1,3,0,5,0,9,7,12,10,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step197733 : Forces 13 101 12 [1,3,0,5,0,9,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step287159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287160⟩, True.intro⟩, step287161⟩, True.intro⟩, True.intro⟩, step287162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123930 : Forces 13 101 11 [1,3,0,5,0,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step197729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197730⟩, True.intro⟩, step197731⟩, True.intro⟩, True.intro⟩, step197732⟩, True.intro⟩, step197733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123931 : Forces 13 101 11 [1,3,0,5,0,9,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step67760 : Forces 13 101 10 [1,3,0,5,0,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step123926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123927⟩, True.intro⟩, step123928⟩, True.intro⟩, True.intro⟩, step123929⟩, step123930⟩, step123931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123932 : Forces 13 101 11 [1,3,0,5,0,0,7,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step123933 : Forces 13 101 11 [1,3,10,5,0,0,7,9,0,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x32992940949c89a2948),(1,p 0x5d325281a294a)] ?_
  decide +kernel

theorem step197734 : Forces 13 101 12 [1,3,0,5,10,0,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step197735 : Forces 13 101 12 [1,3,11,5,10,0,7,9,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step287163 : Forces 13 101 13 [1,3,0,5,10,11,7,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287164 : Forces 13 101 13 [1,3,12,5,10,11,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step287165 : Forces 13 101 13 [1,3,0,5,10,11,7,9,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step287166 : Forces 13 101 13 [1,3,0,5,10,11,7,9,0,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step197736 : Forces 13 101 12 [1,3,0,5,10,11,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step287163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287165⟩, step287166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287167 : Forces 13 101 13 [1,3,0,5,10,0,7,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287168 : Forces 13 101 13 [1,3,12,5,10,0,7,9,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step287169 : Forces 13 101 13 [1,3,0,5,10,12,7,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step287170 : Forces 13 101 13 [1,3,0,5,10,0,7,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step197737 : Forces 13 101 12 [1,3,0,5,10,0,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step287167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287168⟩, True.intro⟩, True.intro⟩, step287169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287171 : Forces 13 101 13 [1,3,0,5,10,0,7,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step287172 : Forces 13 101 13 [1,3,12,5,10,0,7,9,0,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step287173 : Forces 13 101 13 [1,3,0,5,10,12,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step367409 : Forces 13 101 14 [1,3,0,5,10,0,7,9,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step367410 : Forces 13 101 14 [1,3,13,5,10,0,7,9,12,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367411 : Forces 13 101 14 [1,3,0,5,10,13,7,9,12,11,6,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step287174 : Forces 13 101 13 [1,3,0,5,10,0,7,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step367409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367410⟩, True.intro⟩, True.intro⟩, step367411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197738 : Forces 13 101 12 [1,3,0,5,10,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step287171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287172⟩, True.intro⟩, True.intro⟩, step287173⟩, True.intro⟩, True.intro⟩, step287174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123934 : Forces 13 101 11 [1,3,0,5,10,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step197734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197735⟩, True.intro⟩, True.intro⟩, step197736⟩, True.intro⟩, True.intro⟩, step197737⟩, step197738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197739 : Forces 13 101 12 [1,3,0,5,0,10,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step197740 : Forces 13 101 12 [1,3,11,5,0,10,7,9,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step197741 : Forces 13 101 12 [1,3,0,5,11,10,7,9,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step287175 : Forces 13 101 13 [1,3,0,5,0,10,7,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287176 : Forces 13 101 13 [1,3,12,5,0,10,7,9,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step287177 : Forces 13 101 13 [1,3,0,5,12,10,7,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step287178 : Forces 13 101 13 [1,3,0,5,0,10,7,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step197742 : Forces 13 101 12 [1,3,0,5,0,10,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step287175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287176⟩, True.intro⟩, step287177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197743 : Forces 13 101 12 [1,3,0,5,0,10,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step123935 : Forces 13 101 11 [1,3,0,5,0,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step197739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197740⟩, True.intro⟩, step197741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197742⟩, step197743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197744 : Forces 13 101 12 [1,3,0,5,0,0,7,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step197745 : Forces 13 101 12 [1,3,11,5,0,0,7,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step197746 : Forces 13 101 12 [1,3,0,5,11,0,7,9,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step287179 : Forces 13 101 13 [1,3,0,5,0,11,7,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287180 : Forces 13 101 13 [1,3,12,5,0,11,7,9,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step367412 : Forces 13 101 14 [1,3,0,5,12,11,7,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367413 : Forces 13 101 14 [1,3,13,5,12,11,7,9,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step367414 : Forces 13 101 14 [1,3,0,5,12,11,7,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step287181 : Forces 13 101 13 [1,3,0,5,12,11,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step367412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287182 : Forces 13 101 13 [1,3,0,5,0,11,7,9,10,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step197747 : Forces 13 101 12 [1,3,0,5,0,11,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step287179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287180⟩, True.intro⟩, step287181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197748 : Forces 13 101 12 [1,3,0,5,0,0,7,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step123936 : Forces 13 101 11 [1,3,0,5,0,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step197744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197745⟩, True.intro⟩, step197746⟩, step197747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123937 : Forces 13 101 11 [1,3,0,5,0,0,7,9,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step67761 : Forces 13 101 10 [1,3,0,5,0,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step123932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123933⟩, True.intro⟩, step123934⟩, step123935⟩, True.intro⟩, True.intro⟩, step123936⟩, step123937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123938 : Forces 13 101 11 [1,3,0,5,0,0,7,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step123939 : Forces 13 101 11 [1,3,10,5,0,0,7,0,9,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1931492a4a0e44f18a40a51852882942),(1250,p 0x2e52924c841c7962948),(417,p 0x52944c841c6962948)] ?_
  decide +kernel

theorem step197749 : Forces 13 101 12 [1,3,0,5,10,0,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197750 : Forces 13 101 12 [1,3,11,5,10,0,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step287183 : Forces 13 101 13 [1,3,0,5,10,11,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287184 : Forces 13 101 13 [1,3,12,5,10,11,7,0,9,0,6,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step287185 : Forces 13 101 13 [1,3,0,5,10,11,7,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step287186 : Forces 13 101 13 [1,3,0,5,10,11,7,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step197751 : Forces 13 101 12 [1,3,0,5,10,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step287183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287185⟩, True.intro⟩, step287186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287187 : Forces 13 101 13 [1,3,0,5,10,0,7,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287188 : Forces 13 101 13 [1,3,12,5,10,0,7,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step287189 : Forces 13 101 13 [1,3,0,5,10,12,7,11,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step287190 : Forces 13 101 13 [1,3,0,5,10,0,7,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step197752 : Forces 13 101 12 [1,3,0,5,10,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step287187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287188⟩, True.intro⟩, True.intro⟩, step287189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287191 : Forces 13 101 13 [1,3,0,5,10,0,7,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287192 : Forces 13 101 13 [1,3,12,5,10,0,7,0,9,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step287193 : Forces 13 101 13 [1,3,0,5,10,12,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step287194 : Forces 13 101 13 [1,3,0,5,10,0,7,12,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step197753 : Forces 13 101 12 [1,3,0,5,10,0,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step287191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287192⟩, True.intro⟩, True.intro⟩, step287193⟩, True.intro⟩, step287194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123940 : Forces 13 101 11 [1,3,0,5,10,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step197749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197750⟩, True.intro⟩, True.intro⟩, step197751⟩, True.intro⟩, step197752⟩, True.intro⟩, step197753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197754 : Forces 13 101 12 [1,3,0,5,0,10,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step197755 : Forces 13 101 12 [1,3,11,5,0,10,7,0,9,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step287195 : Forces 13 101 13 [1,3,0,5,11,10,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287196 : Forces 13 101 13 [1,3,12,5,11,10,7,0,9,0,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step287197 : Forces 13 101 13 [1,3,0,5,11,10,7,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step287198 : Forces 13 101 13 [1,3,0,5,11,10,7,0,9,12,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step197756 : Forces 13 101 12 [1,3,0,5,11,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step287195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287197⟩, True.intro⟩, step287198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287199 : Forces 13 101 13 [1,3,0,5,0,10,7,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287200 : Forces 13 101 13 [1,3,12,5,0,10,7,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step287201 : Forces 13 101 13 [1,3,0,5,12,10,7,11,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step287202 : Forces 13 101 13 [1,3,0,5,0,10,7,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step197757 : Forces 13 101 12 [1,3,0,5,0,10,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step287199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287200⟩, True.intro⟩, step287201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197758 : Forces 13 101 12 [1,3,0,5,0,10,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step123941 : Forces 13 101 11 [1,3,0,5,0,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step197754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197755⟩, True.intro⟩, step197756⟩, True.intro⟩, True.intro⟩, step197757⟩, True.intro⟩, step197758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197759 : Forces 13 101 12 [1,3,0,5,0,0,7,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step197760 : Forces 13 101 12 [1,3,11,5,0,0,7,10,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step287203 : Forces 13 101 13 [1,3,0,5,11,0,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287204 : Forces 13 101 13 [1,3,12,5,11,0,7,10,9,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step287205 : Forces 13 101 13 [1,3,0,5,11,12,7,10,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step367415 : Forces 13 101 14 [1,3,0,5,11,0,7,10,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step367416 : Forces 13 101 14 [1,3,13,5,11,0,7,10,9,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step367417 : Forces 13 101 14 [1,3,0,5,11,13,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step287206 : Forces 13 101 13 [1,3,0,5,11,0,7,10,9,12,6,2] [] Required := by
  refine splitGap ?_ step367415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367416⟩, True.intro⟩, True.intro⟩, step367417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197761 : Forces 13 101 12 [1,3,0,5,11,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step287203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287204⟩, True.intro⟩, True.intro⟩, step287205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287207 : Forces 13 101 13 [1,3,0,5,0,11,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287208 : Forces 13 101 13 [1,3,12,5,0,11,7,10,9,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step287209 : Forces 13 101 13 [1,3,0,5,12,11,7,10,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step287210 : Forces 13 101 13 [1,3,0,5,0,11,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step197762 : Forces 13 101 12 [1,3,0,5,0,11,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step287207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287208⟩, True.intro⟩, step287209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197763 : Forces 13 101 12 [1,3,0,5,0,0,7,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step123942 : Forces 13 101 11 [1,3,0,5,0,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step197759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197760⟩, True.intro⟩, step197761⟩, step197762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197764 : Forces 13 101 12 [1,3,0,5,0,0,7,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step197765 : Forces 13 101 12 [1,3,11,5,0,0,7,0,9,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197766 : Forces 13 101 12 [1,3,0,5,11,0,7,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step197767 : Forces 13 101 12 [1,3,0,5,0,11,7,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step197768 : Forces 13 101 12 [1,3,0,5,0,0,7,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step123943 : Forces 13 101 11 [1,3,0,5,0,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step197764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197765⟩, True.intro⟩, step197766⟩, step197767⟩, True.intro⟩, step197768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67762 : Forces 13 101 10 [1,3,0,5,0,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step123938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123939⟩, True.intro⟩, step123940⟩, step123941⟩, True.intro⟩, step123942⟩, True.intro⟩, step123943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123944 : Forces 13 101 11 [1,3,0,5,0,0,7,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step123945 : Forces 13 101 11 [1,3,10,5,0,0,7,0,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123946 : Forces 13 101 11 [1,3,0,5,10,0,7,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step123947 : Forces 13 101 11 [1,3,0,5,0,10,7,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step123948 : Forces 13 101 11 [1,3,0,5,0,0,7,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step197769 : Forces 13 101 12 [1,3,0,5,0,0,7,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step197770 : Forces 13 101 12 [1,3,11,5,0,0,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step287211 : Forces 13 101 13 [1,3,0,5,11,0,7,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287212 : Forces 13 101 13 [1,3,12,5,11,0,7,0,10,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step287213 : Forces 13 101 13 [1,3,0,5,11,12,7,0,10,9,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step287214 : Forces 13 101 13 [1,3,0,5,11,0,7,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step197771 : Forces 13 101 12 [1,3,0,5,11,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step287211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287212⟩, True.intro⟩, True.intro⟩, step287213⟩, True.intro⟩, step287214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287215 : Forces 13 101 13 [1,3,0,5,0,11,7,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step287216 : Forces 13 101 13 [1,3,12,5,0,11,7,0,10,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step287217 : Forces 13 101 13 [1,3,0,5,12,11,7,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step287218 : Forces 13 101 13 [1,3,0,5,0,11,7,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step197772 : Forces 13 101 12 [1,3,0,5,0,11,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step287215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287216⟩, True.intro⟩, step287217⟩, True.intro⟩, True.intro⟩, step287218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287219 : Forces 13 101 13 [1,3,0,5,0,0,7,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step287220 : Forces 13 101 13 [1,3,12,5,0,0,7,11,10,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step287221 : Forces 13 101 13 [1,3,0,5,12,0,7,11,10,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step287222 : Forces 13 101 13 [1,3,0,5,0,12,7,11,10,9,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step197773 : Forces 13 101 12 [1,3,0,5,0,0,7,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step287219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287220⟩, True.intro⟩, step287221⟩, step287222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123949 : Forces 13 101 11 [1,3,0,5,0,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step197769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197770⟩, True.intro⟩, step197771⟩, step197772⟩, True.intro⟩, step197773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67763 : Forces 13 101 10 [1,3,0,5,0,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step123944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123945⟩, True.intro⟩, step123946⟩, step123947⟩, True.intro⟩, step123948⟩, step123949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31907 : Forces 13 101 9 [1,3,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step67757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67758⟩, True.intro⟩, step67759⟩, step67760⟩, True.intro⟩, step67761⟩, step67762⟩, step67763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14383 : Forces 13 101 8 [1,3,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step31907
  decide +kernel

end Pure13L101
