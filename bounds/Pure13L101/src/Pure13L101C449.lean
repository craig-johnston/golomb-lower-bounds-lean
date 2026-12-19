import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step113279 : Forces 13 101 11 [1,5,0,8,0,0,0,2,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step113280 : Forces 13 101 11 [1,5,10,8,0,0,0,2,9,0,4,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a4134cf18a40a51852882942),(2,p 0xa52889a294a),(1,p 0x1a294a),(1,p 0x318c)] ?_
  decide +kernel

theorem step268748 : Forces 13 101 13 [1,5,0,8,10,0,0,2,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step268749 : Forces 13 101 13 [1,5,12,8,10,0,0,2,9,0,4,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step358179 : Forces 13 101 14 [1,5,0,8,10,12,0,2,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358180 : Forces 13 101 14 [1,5,13,8,10,12,0,2,9,0,4,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step408474 : Forces 13 101 15 [1,5,0,8,10,12,13,2,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408475 : Forces 13 101 15 [1,5,14,8,10,12,13,2,9,0,4,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step408476 : Forces 13 101 15 [1,5,0,8,10,12,13,2,9,14,4,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step358181 : Forces 13 101 14 [1,5,0,8,10,12,13,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step408474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358182 : Forces 13 101 14 [1,5,0,8,10,12,0,2,9,13,4,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step268750 : Forces 13 101 13 [1,5,0,8,10,12,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step358179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358181⟩, True.intro⟩, True.intro⟩, step358182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268751 : Forces 13 101 13 [1,5,0,8,10,0,12,2,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c831431882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step268752 : Forces 13 101 13 [1,5,0,8,10,0,0,2,9,12,4,3] [] Required := by
  refine priced 9999 [(667,p 0x134c831439882c518828c2),(666,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step180902 : Forces 13 101 12 [1,5,0,8,10,0,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step268748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268749⟩, True.intro⟩, True.intro⟩, step268750⟩, step268751⟩, True.intro⟩, True.intro⟩, step268752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113281 : Forces 13 101 11 [1,5,0,8,10,0,0,2,9,0,4,3] [] Required := by
  refine advance 7 9 ?_ step180902
  decide +kernel

theorem step268753 : Forces 13 101 13 [1,5,0,8,0,10,0,2,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step358183 : Forces 13 101 14 [1,5,12,8,0,10,0,2,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step408477 : Forces 13 101 15 [1,5,12,8,13,10,0,2,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408478 : Forces 13 101 15 [1,5,12,8,13,10,14,2,9,0,4,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step408479 : Forces 13 101 15 [1,5,12,8,13,10,0,2,9,14,4,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step358184 : Forces 13 101 14 [1,5,12,8,13,10,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step408477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408478⟩, True.intro⟩, True.intro⟩, step408479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358185 : Forces 13 101 14 [1,5,12,8,0,10,13,2,9,0,4,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step358186 : Forces 13 101 14 [1,5,12,8,0,10,0,2,9,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step268754 : Forces 13 101 13 [1,5,12,8,0,10,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step358183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358184⟩, True.intro⟩, step358185⟩, True.intro⟩, True.intro⟩, step358186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358187 : Forces 13 101 14 [1,5,0,8,12,10,0,2,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step408480 : Forces 13 101 15 [1,5,13,8,12,10,0,2,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408481 : Forces 13 101 15 [1,5,13,8,12,10,14,2,9,0,4,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step408482 : Forces 13 101 15 [1,5,13,8,12,10,0,2,9,14,4,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step358188 : Forces 13 101 14 [1,5,13,8,12,10,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step408480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408481⟩, True.intro⟩, True.intro⟩, step408482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408483 : Forces 13 101 15 [1,5,0,8,12,10,13,2,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408484 : Forces 13 101 15 [1,5,14,8,12,10,13,2,9,0,4,3] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step408485 : Forces 13 101 15 [1,5,0,8,12,10,13,2,9,14,4,3] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step358189 : Forces 13 101 14 [1,5,0,8,12,10,13,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step408483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358190 : Forces 13 101 14 [1,5,0,8,12,10,0,2,9,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step268755 : Forces 13 101 13 [1,5,0,8,12,10,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step358187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358189⟩, True.intro⟩, True.intro⟩, step358190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358191 : Forces 13 101 14 [1,5,0,8,0,10,12,2,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step434040 : Forces 13 101 16 [1,5,13,8,0,10,12,2,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step434041 : Forces 13 101 16 [1,5,13,8,15,10,12,2,9,0,4,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step434042 : Forces 13 101 16 [1,5,13,8,0,10,12,2,9,15,4,3] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step408486 : Forces 13 101 15 [1,5,13,8,0,10,12,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step434040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358192 : Forces 13 101 14 [1,5,13,8,0,10,12,2,9,0,4,3] [] Required := by
  refine advance 6 8 ?_ step408486
  decide +kernel

theorem step358193 : Forces 13 101 14 [1,5,0,8,13,10,12,2,9,0,4,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step358194 : Forces 13 101 14 [1,5,0,8,0,10,12,2,9,13,4,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step268756 : Forces 13 101 13 [1,5,0,8,0,10,12,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step358191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358192⟩, True.intro⟩, step358193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268757 : Forces 13 101 13 [1,5,0,8,0,10,0,2,9,12,4,3] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step180903 : Forces 13 101 12 [1,5,0,8,0,10,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step268753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268754⟩, True.intro⟩, step268755⟩, True.intro⟩, step268756⟩, True.intro⟩, True.intro⟩, step268757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113282 : Forces 13 101 11 [1,5,0,8,0,10,0,2,9,0,4,3] [] Required := by
  refine advance 7 9 ?_ step180903
  decide +kernel

theorem step113283 : Forces 13 101 11 [1,5,0,8,0,0,10,2,9,0,4,3] [] Required := by
  refine priced 9997 [(476,p 0x19314918a40b51c9a231482c518828c2),(476,p 0x19314918a40a51c9a231482c418820c2),(2381,p 0x34529418c6)] ?_
  decide +kernel

theorem step113284 : Forces 13 101 11 [1,5,0,8,0,0,0,2,9,10,4,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step60719 : Forces 13 101 10 [1,5,0,8,0,0,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step113279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113280⟩, True.intro⟩, step113281⟩, step113282⟩, step113283⟩, True.intro⟩, True.intro⟩, step113284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113285 : Forces 13 101 11 [1,5,0,8,0,0,0,2,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step113286 : Forces 13 101 11 [1,5,10,8,0,0,0,2,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step180904 : Forces 13 101 12 [1,5,0,8,10,0,0,2,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step180905 : Forces 13 101 12 [1,5,11,8,10,0,0,2,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step268758 : Forces 13 101 13 [1,5,0,8,10,11,0,2,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268759 : Forces 13 101 13 [1,5,12,8,10,11,0,2,0,9,4,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step434043 : Forces 13 101 16 [1,5,0,8,10,11,12,2,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434044 : Forces 13 101 16 [1,5,15,8,10,11,12,2,0,9,4,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step434045 : Forces 13 101 16 [1,5,0,8,10,11,12,2,15,9,4,3] [] Required := by
  refine collision 4 7 7 12 33 ?_
  decide +kernel

theorem step408487 : Forces 13 101 15 [1,5,0,8,10,11,12,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step434043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358195 : Forces 13 101 14 [1,5,0,8,10,11,12,2,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step408487
  decide +kernel

theorem step268760 : Forces 13 101 13 [1,5,0,8,10,11,12,2,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step358195
  decide +kernel

theorem step268761 : Forces 13 101 13 [1,5,0,8,10,11,0,2,12,9,4,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step180906 : Forces 13 101 12 [1,5,0,8,10,11,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step268758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268760⟩, True.intro⟩, step268761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180907 : Forces 13 101 12 [1,5,0,8,10,0,11,2,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180908 : Forces 13 101 12 [1,5,0,8,10,0,0,2,11,9,4,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step113287 : Forces 13 101 11 [1,5,0,8,10,0,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step180904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180905⟩, True.intro⟩, True.intro⟩, step180906⟩, step180907⟩, True.intro⟩, step180908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180909 : Forces 13 101 12 [1,5,0,8,0,10,0,2,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180910 : Forces 13 101 12 [1,5,11,8,0,10,0,2,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step268762 : Forces 13 101 13 [1,5,0,8,11,10,0,2,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step408488 : Forces 13 101 15 [1,5,12,8,11,10,0,2,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step408489 : Forces 13 101 15 [1,5,12,8,11,10,14,2,0,9,4,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step408490 : Forces 13 101 15 [1,5,12,8,11,10,0,2,14,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step358196 : Forces 13 101 14 [1,5,12,8,11,10,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step408488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408489⟩, True.intro⟩, step408490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268763 : Forces 13 101 13 [1,5,12,8,11,10,0,2,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step358196
  decide +kernel

theorem step434046 : Forces 13 101 16 [1,5,0,8,11,10,12,2,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434047 : Forces 13 101 16 [1,5,15,8,11,10,12,2,0,9,4,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step434048 : Forces 13 101 16 [1,5,0,8,11,10,12,2,15,9,4,3] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step408491 : Forces 13 101 15 [1,5,0,8,11,10,12,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step434046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358197 : Forces 13 101 14 [1,5,0,8,11,10,12,2,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step408491
  decide +kernel

theorem step268764 : Forces 13 101 13 [1,5,0,8,11,10,12,2,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step358197
  decide +kernel

theorem step268765 : Forces 13 101 13 [1,5,0,8,11,10,0,2,12,9,4,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step180911 : Forces 13 101 12 [1,5,0,8,11,10,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step268762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268764⟩, True.intro⟩, step268765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180912 : Forces 13 101 12 [1,5,0,8,0,10,11,2,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180913 : Forces 13 101 12 [1,5,0,8,0,10,0,2,11,9,4,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step113288 : Forces 13 101 11 [1,5,0,8,0,10,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step180909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180910⟩, True.intro⟩, step180911⟩, True.intro⟩, step180912⟩, True.intro⟩, step180913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180914 : Forces 13 101 12 [1,5,0,8,0,0,10,2,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step180915 : Forces 13 101 12 [1,5,11,8,0,0,10,2,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step408492 : Forces 13 101 15 [1,5,0,8,11,0,10,2,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408493 : Forces 13 101 15 [1,5,14,8,11,0,10,2,0,9,4,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step434049 : Forces 13 101 16 [1,5,0,8,11,14,10,2,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449392 : Forces 13 101 18 [1,5,15,8,11,14,10,2,0,9,4,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449393 : Forces 13 101 18 [1,5,15,8,11,14,10,2,17,9,4,3] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step445130 : Forces 13 101 17 [1,5,15,8,11,14,10,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step449392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434050 : Forces 13 101 16 [1,5,15,8,11,14,10,2,0,9,4,3] [] Required := by
  refine advance 9 12 ?_ step445130
  decide +kernel

theorem step434051 : Forces 13 101 16 [1,5,0,8,11,14,10,2,15,9,4,3] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step408494 : Forces 13 101 15 [1,5,0,8,11,14,10,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step434049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408495 : Forces 13 101 15 [1,5,0,8,11,0,10,2,14,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step358198 : Forces 13 101 14 [1,5,0,8,11,0,10,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step408492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408493⟩, True.intro⟩, True.intro⟩, step408494⟩, True.intro⟩, True.intro⟩, step408495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268766 : Forces 13 101 13 [1,5,0,8,11,0,10,2,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step358198
  decide +kernel

theorem step180916 : Forces 13 101 12 [1,5,0,8,11,0,10,2,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step268766
  decide +kernel

theorem step408496 : Forces 13 101 15 [1,5,0,8,0,11,10,2,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step434052 : Forces 13 101 16 [1,5,14,8,0,11,10,2,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step434053 : Forces 13 101 16 [1,5,14,8,15,11,10,2,0,9,4,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step434054 : Forces 13 101 16 [1,5,14,8,0,11,10,2,15,9,4,3] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step408497 : Forces 13 101 15 [1,5,14,8,0,11,10,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step434052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434055 : Forces 13 101 16 [1,5,0,8,14,11,10,2,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434056 : Forces 13 101 16 [1,5,15,8,14,11,10,2,0,9,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step434057 : Forces 13 101 16 [1,5,0,8,14,11,10,2,15,9,4,3] [] Required := by
  refine collision 3 6 7 12 33 ?_
  decide +kernel

theorem step408498 : Forces 13 101 15 [1,5,0,8,14,11,10,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step434055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408499 : Forces 13 101 15 [1,5,0,8,0,11,10,2,14,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step358199 : Forces 13 101 14 [1,5,0,8,0,11,10,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step408496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408497⟩, True.intro⟩, step408498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268767 : Forces 13 101 13 [1,5,0,8,0,11,10,2,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step358199
  decide +kernel

theorem step180917 : Forces 13 101 12 [1,5,0,8,0,11,10,2,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step268767
  decide +kernel

theorem step180918 : Forces 13 101 12 [1,5,0,8,0,0,10,2,11,9,4,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step113289 : Forces 13 101 11 [1,5,0,8,0,0,10,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step180914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180915⟩, True.intro⟩, step180916⟩, step180917⟩, True.intro⟩, True.intro⟩, step180918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113290 : Forces 13 101 11 [1,5,0,8,0,0,0,2,10,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step60720 : Forces 13 101 10 [1,5,0,8,0,0,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step113285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113286⟩, True.intro⟩, step113287⟩, step113288⟩, step113289⟩, True.intro⟩, step113290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60721 : Forces 13 101 10 [1,5,0,0,8,0,0,2,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step113291 : Forces 13 101 11 [1,5,9,0,8,0,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step180919 : Forces 13 101 12 [1,5,9,10,8,0,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step180920 : Forces 13 101 12 [1,5,9,10,8,11,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step180921 : Forces 13 101 12 [1,5,9,10,8,0,11,2,0,0,4,3] [] Required := by
  refine priced 5 [(1,p 0xca64a50252722318a),(1,p 0x174c94a0318c)] ?_
  decide +kernel

theorem step180922 : Forces 13 101 12 [1,5,9,10,8,0,0,2,11,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482699062863103186),(1,p 0x294a22318c)] ?_
  decide +kernel

theorem step180923 : Forces 13 101 12 [1,5,9,10,8,0,0,2,0,11,4,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step113292 : Forces 13 101 11 [1,5,9,10,8,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180920⟩, step180921⟩, True.intro⟩, step180922⟩, step180923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180924 : Forces 13 101 12 [1,5,9,0,8,10,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step268768 : Forces 13 101 13 [1,5,9,11,8,10,0,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step268769 : Forces 13 101 13 [1,5,9,11,8,10,12,2,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step268770 : Forces 13 101 13 [1,5,9,11,8,10,0,2,12,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step268771 : Forces 13 101 13 [1,5,9,11,8,10,0,2,0,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step180925 : Forces 13 101 12 [1,5,9,11,8,10,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268769⟩, True.intro⟩, step268770⟩, step268771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268772 : Forces 13 101 13 [1,5,9,0,8,10,11,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step268773 : Forces 13 101 13 [1,5,9,12,8,10,11,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step268774 : Forces 13 101 13 [1,5,9,0,8,10,11,2,12,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step268775 : Forces 13 101 13 [1,5,9,0,8,10,11,2,0,12,4,3] [] Required := by
  refine priced 10000 [(476,p 0xa94940949c68a41852082902),(1905,p 0x4c94a02908),(1905,p 0x4c94a02108)] ?_
  decide +kernel

theorem step180926 : Forces 13 101 12 [1,5,9,0,8,10,11,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268774⟩, step268775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268776 : Forces 13 101 13 [1,5,9,0,8,10,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step268777 : Forces 13 101 13 [1,5,9,12,8,10,0,2,11,0,4,3] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904c939841ca),(556,p 0x41ce)] ?_
  decide +kernel

theorem step268778 : Forces 13 101 13 [1,5,9,0,8,10,12,2,11,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step268779 : Forces 13 101 13 [1,5,9,0,8,10,0,2,11,12,4,3] [] Required := by
  refine priced 2 [(1,p 0x839c2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step180927 : Forces 13 101 12 [1,5,9,0,8,10,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step268776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268777⟩, True.intro⟩, True.intro⟩, step268778⟩, True.intro⟩, True.intro⟩, step268779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180928 : Forces 13 101 12 [1,5,9,0,8,10,0,2,0,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step113293 : Forces 13 101 11 [1,5,9,0,8,10,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180925⟩, True.intro⟩, True.intro⟩, step180926⟩, True.intro⟩, step180927⟩, step180928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180929 : Forces 13 101 12 [1,5,9,0,8,0,10,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step358200 : Forces 13 101 14 [1,5,9,11,8,0,10,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step358201 : Forces 13 101 14 [1,5,9,11,8,13,10,2,0,0,4,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step358202 : Forces 13 101 14 [1,5,9,11,8,0,10,2,13,0,4,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step358203 : Forces 13 101 14 [1,5,9,11,8,0,10,2,0,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step268780 : Forces 13 101 13 [1,5,9,11,8,0,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358201⟩, True.intro⟩, True.intro⟩, step358202⟩, step358203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180930 : Forces 13 101 12 [1,5,9,11,8,0,10,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step268780
  decide +kernel

theorem step358204 : Forces 13 101 14 [1,5,9,0,8,11,10,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step358205 : Forces 13 101 14 [1,5,9,13,8,11,10,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step358206 : Forces 13 101 14 [1,5,9,0,8,11,10,2,13,0,4,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step358207 : Forces 13 101 14 [1,5,9,0,8,11,10,2,0,13,4,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step268781 : Forces 13 101 13 [1,5,9,0,8,11,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358206⟩, step358207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180931 : Forces 13 101 12 [1,5,9,0,8,11,10,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step268781
  decide +kernel

theorem step180932 : Forces 13 101 12 [1,5,9,0,8,0,10,2,11,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x18a5063182108),(6667,p 0x63182108)] ?_
  decide +kernel

theorem step180933 : Forces 13 101 12 [1,5,9,0,8,0,10,2,0,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step113294 : Forces 13 101 11 [1,5,9,0,8,0,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180930⟩, True.intro⟩, step180931⟩, True.intro⟩, True.intro⟩, step180932⟩, step180933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180934 : Forces 13 101 12 [1,5,9,0,8,0,0,2,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step180935 : Forces 13 101 12 [1,5,9,11,8,0,0,2,10,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482699062863103186),(1,p 0x294a22318c)] ?_
  decide +kernel

theorem step358208 : Forces 13 101 14 [1,5,9,0,8,11,0,2,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step358209 : Forces 13 101 14 [1,5,9,13,8,11,0,2,10,0,4,3] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904c939841ca),(556,p 0x41ce)] ?_
  decide +kernel

theorem step358210 : Forces 13 101 14 [1,5,9,0,8,11,13,2,10,0,4,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step358211 : Forces 13 101 14 [1,5,9,0,8,11,0,2,10,13,4,3] [] Required := by
  refine priced 2 [(1,p 0x839c2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step268782 : Forces 13 101 13 [1,5,9,0,8,11,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step358208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358209⟩, True.intro⟩, True.intro⟩, step358210⟩, True.intro⟩, True.intro⟩, step358211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180936 : Forces 13 101 12 [1,5,9,0,8,11,0,2,10,0,4,3] [] Required := by
  refine advance 7 9 ?_ step268782
  decide +kernel

theorem step180937 : Forces 13 101 12 [1,5,9,0,8,0,11,2,10,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x18a5063182108),(6667,p 0x63182108)] ?_
  decide +kernel

theorem step180938 : Forces 13 101 12 [1,5,9,0,8,0,0,2,10,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step113295 : Forces 13 101 11 [1,5,9,0,8,0,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step180934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180935⟩, True.intro⟩, step180936⟩, step180937⟩, True.intro⟩, True.intro⟩, step180938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113296 : Forces 13 101 11 [1,5,9,0,8,0,0,2,0,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step60722 : Forces 13 101 10 [1,5,9,0,8,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113292⟩, True.intro⟩, step113293⟩, step113294⟩, True.intro⟩, step113295⟩, step113296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113297 : Forces 13 101 11 [1,5,0,9,8,0,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step180939 : Forces 13 101 12 [1,5,10,9,8,0,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step180940 : Forces 13 101 12 [1,5,10,9,8,11,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step268783 : Forces 13 101 13 [1,5,10,9,8,0,11,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step268784 : Forces 13 101 13 [1,5,10,9,8,12,11,2,0,0,4,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step268785 : Forces 13 101 13 [1,5,10,9,8,0,11,2,12,0,4,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step268786 : Forces 13 101 13 [1,5,10,9,8,0,11,2,0,12,4,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step180941 : Forces 13 101 12 [1,5,10,9,8,0,11,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268784⟩, True.intro⟩, True.intro⟩, step268785⟩, step268786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180942 : Forces 13 101 12 [1,5,10,9,8,0,0,2,11,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482699062863103186),(1,p 0x294a22318c)] ?_
  decide +kernel

theorem step180943 : Forces 13 101 12 [1,5,10,9,8,0,0,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step113298 : Forces 13 101 11 [1,5,10,9,8,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180940⟩, step180941⟩, True.intro⟩, step180942⟩, step180943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180944 : Forces 13 101 12 [1,5,0,9,8,10,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step180945 : Forces 13 101 12 [1,5,11,9,8,10,0,2,0,0,4,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step268787 : Forces 13 101 13 [1,5,0,9,8,10,11,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step268788 : Forces 13 101 13 [1,5,12,9,8,10,11,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step268789 : Forces 13 101 13 [1,5,0,9,8,10,11,2,12,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step408500 : Forces 13 101 15 [1,5,0,9,8,10,11,2,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408501 : Forces 13 101 15 [1,5,14,9,8,10,11,2,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step408502 : Forces 13 101 15 [1,5,0,9,8,10,11,2,14,12,4,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step358212 : Forces 13 101 14 [1,5,0,9,8,10,11,2,0,12,4,3] [] Required := by
  refine splitGap ?_ step408500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268790 : Forces 13 101 13 [1,5,0,9,8,10,11,2,0,12,4,3] [] Required := by
  refine advance 6 8 ?_ step358212
  decide +kernel

theorem step180946 : Forces 13 101 12 [1,5,0,9,8,10,11,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268789⟩, step268790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268791 : Forces 13 101 13 [1,5,0,9,8,10,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step268792 : Forces 13 101 13 [1,5,12,9,8,10,0,2,11,0,4,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step268793 : Forces 13 101 13 [1,5,0,9,8,10,12,2,11,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step268794 : Forces 13 101 13 [1,5,0,9,8,10,0,2,11,12,4,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step180947 : Forces 13 101 12 [1,5,0,9,8,10,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step268791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268793⟩, True.intro⟩, True.intro⟩, step268794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180948 : Forces 13 101 12 [1,5,0,9,8,10,0,2,0,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step113299 : Forces 13 101 11 [1,5,0,9,8,10,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180946⟩, True.intro⟩, step180947⟩, step180948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180949 : Forces 13 101 12 [1,5,0,9,8,0,10,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step180950 : Forces 13 101 12 [1,5,11,9,8,0,10,2,0,0,4,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step358213 : Forces 13 101 14 [1,5,0,9,8,11,10,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step358214 : Forces 13 101 14 [1,5,13,9,8,11,10,2,0,0,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step358215 : Forces 13 101 14 [1,5,0,9,8,11,10,2,13,0,4,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step358216 : Forces 13 101 14 [1,5,0,9,8,11,10,2,0,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step268795 : Forces 13 101 13 [1,5,0,9,8,11,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358215⟩, step358216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180951 : Forces 13 101 12 [1,5,0,9,8,11,10,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step268795
  decide +kernel

theorem step180952 : Forces 13 101 12 [1,5,0,9,8,0,10,2,11,0,4,3] [] Required := by
  refine priced 10005 [(625,p 0xc98a48c5205a8e4c9314418834518828c2),(313,p 0xc98a48c520528e4c831431882c518828c2),(937,p 0x18c6)] ?_
  decide +kernel

theorem step358217 : Forces 13 101 14 [1,5,0,9,8,0,10,2,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step358218 : Forces 13 101 14 [1,5,13,9,8,0,10,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step408503 : Forces 13 101 15 [1,5,0,9,8,13,10,2,0,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408504 : Forces 13 101 15 [1,5,14,9,8,13,10,2,0,11,4,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step408505 : Forces 13 101 15 [1,5,0,9,8,13,10,2,14,11,4,3] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step358219 : Forces 13 101 14 [1,5,0,9,8,13,10,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step408503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358220 : Forces 13 101 14 [1,5,0,9,8,0,10,2,13,11,4,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268796 : Forces 13 101 13 [1,5,0,9,8,0,10,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step358217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358218⟩, True.intro⟩, True.intro⟩, step358219⟩, True.intro⟩, True.intro⟩, step358220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180953 : Forces 13 101 12 [1,5,0,9,8,0,10,2,0,11,4,3] [] Required := by
  refine advance 6 8 ?_ step268796
  decide +kernel

theorem step113300 : Forces 13 101 11 [1,5,0,9,8,0,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180950⟩, True.intro⟩, True.intro⟩, step180951⟩, True.intro⟩, True.intro⟩, step180952⟩, step180953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180954 : Forces 13 101 12 [1,5,0,9,8,0,0,2,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step180955 : Forces 13 101 12 [1,5,11,9,8,0,0,2,10,0,4,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step358221 : Forces 13 101 14 [1,5,0,9,8,11,0,2,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358222 : Forces 13 101 14 [1,5,13,9,8,11,0,2,10,0,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step358223 : Forces 13 101 14 [1,5,0,9,8,11,13,2,10,0,4,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step358224 : Forces 13 101 14 [1,5,0,9,8,11,0,2,10,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step268797 : Forces 13 101 13 [1,5,0,9,8,11,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step358221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358223⟩, True.intro⟩, True.intro⟩, step358224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180956 : Forces 13 101 12 [1,5,0,9,8,11,0,2,10,0,4,3] [] Required := by
  refine advance 7 9 ?_ step268797
  decide +kernel

theorem step180957 : Forces 13 101 12 [1,5,0,9,8,0,11,2,10,0,4,3] [] Required := by
  refine priced 10005 [(625,p 0xc98a48c5205a8e4c9314418834518828c2),(313,p 0xc98a48c520528e4c831431882c518828c2),(937,p 0x18c6)] ?_
  decide +kernel

theorem step180958 : Forces 13 101 12 [1,5,0,9,8,0,0,2,10,11,4,3] [] Required := by
  refine priced 9999 [(667,p 0x134c831439882c518828c2),(666,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step113301 : Forces 13 101 11 [1,5,0,9,8,0,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step180954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180955⟩, True.intro⟩, True.intro⟩, step180956⟩, step180957⟩, True.intro⟩, True.intro⟩, step180958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113302 : Forces 13 101 11 [1,5,0,9,8,0,0,2,0,10,4,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step60723 : Forces 13 101 10 [1,5,0,9,8,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113298⟩, True.intro⟩, True.intro⟩, step113299⟩, step113300⟩, True.intro⟩, step113301⟩, step113302⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
