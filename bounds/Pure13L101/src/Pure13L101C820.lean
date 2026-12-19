import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32037 : Forces 13 101 9 [1,3,0,7,5,0,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831439882c518828c2),(1,p 0xcb2c929413447314318824418820c2),(1,p 0x6594c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step32038 : Forces 13 101 9 [1,3,8,7,5,0,0,6,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step32039 : Forces 13 101 9 [1,3,0,7,5,8,0,6,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step68129 : Forces 13 101 10 [1,3,0,7,5,0,8,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x6596494a04a4e447314318824418820c2),(1,p 0x1965325281e318a1c318818c2)] ?_
  decide +kernel

theorem step68130 : Forces 13 101 10 [1,3,9,7,5,0,8,6,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step68131 : Forces 13 101 10 [1,3,0,7,5,9,8,6,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step68132 : Forces 13 101 10 [1,3,0,7,5,0,8,6,9,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step68133 : Forces 13 101 10 [1,3,0,7,5,0,8,6,0,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step124442 : Forces 13 101 11 [1,3,0,7,5,0,8,6,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124443 : Forces 13 101 11 [1,3,10,7,5,0,8,6,0,0,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step124444 : Forces 13 101 11 [1,3,0,7,5,10,8,6,0,0,9,2] [] Required := by
  refine priced 25 [(1,p 0xcb2625031271493094944a483c718838c2),(1,p 0x32c94940a49c4a4c34518828c2),(4,p 0x5294)] ?_
  decide +kernel

theorem step124445 : Forces 13 101 11 [1,3,0,7,5,0,8,6,10,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step368031 : Forces 13 101 14 [1,3,0,7,5,0,8,6,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step368032 : Forces 13 101 14 [1,3,13,7,5,0,8,6,0,10,9,2] [] Required := by
  refine priced 8 [(1,p 0x64b4a04a4e4483143988)] ?_
  decide +kernel

theorem step368033 : Forces 13 101 14 [1,3,0,7,5,13,8,6,0,10,9,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step368034 : Forces 13 101 14 [1,3,0,7,5,0,8,6,13,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step288127 : Forces 13 101 13 [1,3,0,7,5,0,8,6,0,10,9,2] [] Required := by
  refine splitGap ?_ step368031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368032⟩, True.intro⟩, True.intro⟩, step368033⟩, True.intro⟩, True.intro⟩, step368034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198294 : Forces 13 101 12 [1,3,0,7,5,0,8,6,0,10,9,2] [] Required := by
  refine advance 3 5 ?_ step288127
  decide +kernel

theorem step124446 : Forces 13 101 11 [1,3,0,7,5,0,8,6,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step198294
  decide +kernel

theorem step68134 : Forces 13 101 10 [1,3,0,7,5,0,8,6,0,0,9,2] [] Required := by
  refine splitGap ?_ step124442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124443⟩, True.intro⟩, True.intro⟩, step124444⟩, True.intro⟩, True.intro⟩, step124445⟩, step124446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32040 : Forces 13 101 9 [1,3,0,7,5,0,8,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step68129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68130⟩, True.intro⟩, True.intro⟩, step68131⟩, True.intro⟩, True.intro⟩, step68132⟩, step68133⟩, step68134⟩, True.intro⟩
  decide +kernel

theorem step32041 : Forces 13 101 9 [1,3,0,7,5,0,0,6,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step68135 : Forces 13 101 10 [1,3,0,7,5,0,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step68136 : Forces 13 101 10 [1,3,9,7,5,0,0,6,0,8,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step68137 : Forces 13 101 10 [1,3,0,7,5,9,0,6,0,8,0,2] [] Required := by
  refine priced 33 [(2,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step68138 : Forces 13 101 10 [1,3,0,7,5,0,9,6,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step68139 : Forces 13 101 10 [1,3,0,7,5,0,0,6,9,8,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step124447 : Forces 13 101 11 [1,3,0,7,5,0,0,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step124448 : Forces 13 101 11 [1,3,10,7,5,0,0,6,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step368035 : Forces 13 101 14 [1,3,0,7,5,10,0,6,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step368036 : Forces 13 101 14 [1,3,13,7,5,10,0,6,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368037 : Forces 13 101 14 [1,3,0,7,5,10,13,6,0,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step368038 : Forces 13 101 14 [1,3,0,7,5,10,0,6,13,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step288128 : Forces 13 101 13 [1,3,0,7,5,10,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step368035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368037⟩, True.intro⟩, step368038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198295 : Forces 13 101 12 [1,3,0,7,5,10,0,6,0,8,9,2] [] Required := by
  refine advance 3 5 ?_ step288128
  decide +kernel

theorem step124449 : Forces 13 101 11 [1,3,0,7,5,10,0,6,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198295
  decide +kernel

theorem step368039 : Forces 13 101 14 [1,3,0,7,5,0,10,6,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step368040 : Forces 13 101 14 [1,3,13,7,5,0,10,6,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step413672 : Forces 13 101 15 [1,3,0,7,5,13,10,6,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413673 : Forces 13 101 15 [1,3,14,7,5,13,10,6,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413674 : Forces 13 101 15 [1,3,0,7,5,13,10,6,14,8,9,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step368041 : Forces 13 101 14 [1,3,0,7,5,13,10,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step413672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368042 : Forces 13 101 14 [1,3,0,7,5,0,10,6,13,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step288129 : Forces 13 101 13 [1,3,0,7,5,0,10,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step368039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368040⟩, True.intro⟩, True.intro⟩, step368041⟩, True.intro⟩, True.intro⟩, step368042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198296 : Forces 13 101 12 [1,3,0,7,5,0,10,6,0,8,9,2] [] Required := by
  refine advance 3 5 ?_ step288129
  decide +kernel

theorem step124450 : Forces 13 101 11 [1,3,0,7,5,0,10,6,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198296
  decide +kernel

theorem step124451 : Forces 13 101 11 [1,3,0,7,5,0,0,6,10,8,9,2] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step68140 : Forces 13 101 10 [1,3,0,7,5,0,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step124447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124448⟩, True.intro⟩, True.intro⟩, step124449⟩, step124450⟩, True.intro⟩, step124451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32042 : Forces 13 101 9 [1,3,0,7,5,0,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step68135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68136⟩, True.intro⟩, True.intro⟩, step68137⟩, step68138⟩, True.intro⟩, step68139⟩, True.intro⟩, step68140⟩, True.intro⟩
  decide +kernel

theorem step68141 : Forces 13 101 10 [1,3,0,7,5,0,0,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step68142 : Forces 13 101 10 [1,3,9,7,5,0,0,6,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step68143 : Forces 13 101 10 [1,3,0,7,5,9,0,6,0,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step198297 : Forces 13 101 12 [1,3,0,7,5,0,9,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198298 : Forces 13 101 12 [1,3,11,7,5,0,9,6,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step198299 : Forces 13 101 12 [1,3,0,7,5,11,9,6,0,0,8,2] [] Required := by
  refine priced 9997 [(294,p 0x65931281493894984a4a34618830c2),(294,p 0x32c98940a49c4a4c34618830c2),(294,p 0x32c98940a49c4a4c34518828c2),(1177,p 0x5294)] ?_
  decide +kernel

theorem step368043 : Forces 13 101 14 [1,3,0,7,5,0,9,6,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step368044 : Forces 13 101 14 [1,3,13,7,5,0,9,6,11,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step368045 : Forces 13 101 14 [1,3,0,7,5,13,9,6,11,0,8,2] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step368046 : Forces 13 101 14 [1,3,0,7,5,0,9,6,11,13,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step288130 : Forces 13 101 13 [1,3,0,7,5,0,9,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step368043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368044⟩, True.intro⟩, True.intro⟩, step368045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198300 : Forces 13 101 12 [1,3,0,7,5,0,9,6,11,0,8,2] [] Required := by
  refine advance 3 5 ?_ step288130
  decide +kernel

theorem step368047 : Forces 13 101 14 [1,3,0,7,5,0,9,6,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step368048 : Forces 13 101 14 [1,3,13,7,5,0,9,6,0,11,8,2] [] Required := by
  refine priced 8 [(1,p 0x64b4a04a4e4483143988)] ?_
  decide +kernel

theorem step413675 : Forces 13 101 15 [1,3,0,7,5,13,9,6,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413676 : Forces 13 101 15 [1,3,14,7,5,13,9,6,0,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step413677 : Forces 13 101 15 [1,3,0,7,5,13,9,6,14,11,8,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step368049 : Forces 13 101 14 [1,3,0,7,5,13,9,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step413675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368050 : Forces 13 101 14 [1,3,0,7,5,0,9,6,13,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step288131 : Forces 13 101 13 [1,3,0,7,5,0,9,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step368047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368048⟩, True.intro⟩, True.intro⟩, step368049⟩, True.intro⟩, True.intro⟩, step368050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198301 : Forces 13 101 12 [1,3,0,7,5,0,9,6,0,11,8,2] [] Required := by
  refine advance 3 5 ?_ step288131
  decide +kernel

theorem step124452 : Forces 13 101 11 [1,3,0,7,5,0,9,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step198297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198298⟩, True.intro⟩, True.intro⟩, step198299⟩, True.intro⟩, True.intro⟩, step198300⟩, step198301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68144 : Forces 13 101 10 [1,3,0,7,5,0,9,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124452
  decide +kernel

theorem step198302 : Forces 13 101 12 [1,3,0,7,5,0,0,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step198303 : Forces 13 101 12 [1,3,11,7,5,0,0,6,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step198304 : Forces 13 101 12 [1,3,0,7,5,11,0,6,9,0,8,2] [] Required := by
  refine priced 33 [(2,p 0xc98a48c520a92730839441c834618830c2),(1,p 0xc98a48c520a92730839441c82c518828c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step368051 : Forces 13 101 14 [1,3,0,7,5,0,11,6,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step368052 : Forces 13 101 14 [1,3,13,7,5,0,11,6,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step368053 : Forces 13 101 14 [1,3,0,7,5,13,11,6,9,0,8,2] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step368054 : Forces 13 101 14 [1,3,0,7,5,0,11,6,9,13,8,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step288132 : Forces 13 101 13 [1,3,0,7,5,0,11,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step368051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368052⟩, True.intro⟩, True.intro⟩, step368053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198305 : Forces 13 101 12 [1,3,0,7,5,0,11,6,9,0,8,2] [] Required := by
  refine advance 3 5 ?_ step288132
  decide +kernel

theorem step198306 : Forces 13 101 12 [1,3,0,7,5,0,0,6,9,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step124453 : Forces 13 101 11 [1,3,0,7,5,0,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step198302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198303⟩, True.intro⟩, True.intro⟩, step198304⟩, step198305⟩, True.intro⟩, True.intro⟩, step198306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68145 : Forces 13 101 10 [1,3,0,7,5,0,0,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124453
  decide +kernel

theorem step198307 : Forces 13 101 12 [1,3,0,7,5,0,0,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step198308 : Forces 13 101 12 [1,3,11,7,5,0,0,6,0,9,8,2] [] Required := by
  refine priced 18 [(1,p 0xc9894134c83143988),(1,p 0xc9294134473143188),(1,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step368055 : Forces 13 101 14 [1,3,0,7,5,11,0,6,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step368056 : Forces 13 101 14 [1,3,13,7,5,11,0,6,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368057 : Forces 13 101 14 [1,3,0,7,5,11,13,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step368058 : Forces 13 101 14 [1,3,0,7,5,11,0,6,13,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step288133 : Forces 13 101 13 [1,3,0,7,5,11,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step368055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368057⟩, True.intro⟩, step368058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198309 : Forces 13 101 12 [1,3,0,7,5,11,0,6,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step288133
  decide +kernel

theorem step198310 : Forces 13 101 12 [1,3,0,7,5,0,11,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step198311 : Forces 13 101 12 [1,3,0,7,5,0,0,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step124454 : Forces 13 101 11 [1,3,0,7,5,0,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step198307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198308⟩, True.intro⟩, True.intro⟩, step198309⟩, step198310⟩, True.intro⟩, step198311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68146 : Forces 13 101 10 [1,3,0,7,5,0,0,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step124454
  decide +kernel

theorem step32043 : Forces 13 101 9 [1,3,0,7,5,0,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step68141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68142⟩, True.intro⟩, True.intro⟩, step68143⟩, step68144⟩, True.intro⟩, step68145⟩, step68146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14413 : Forces 13 101 8 [1,3,0,7,5,0,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step32037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32038⟩, True.intro⟩, True.intro⟩, step32039⟩, step32040⟩, True.intro⟩, step32041⟩, step32042⟩, step32043⟩, True.intro⟩
  decide +kernel

theorem step32044 : Forces 13 101 9 [1,3,0,0,5,7,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step32045 : Forces 13 101 9 [1,3,8,0,5,7,0,6,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step32046 : Forces 13 101 9 [1,3,0,8,5,7,0,6,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step32047 : Forces 13 101 9 [1,3,0,0,5,7,8,6,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step68147 : Forces 13 101 10 [1,3,0,0,5,7,0,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step68148 : Forces 13 101 10 [1,3,9,0,5,7,0,6,8,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68149 : Forces 13 101 10 [1,3,0,9,5,7,0,6,8,0,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step68150 : Forces 13 101 10 [1,3,0,0,5,7,9,6,8,0,0,2] [] Required := by
  refine priced 99 [(5,p 0x32c98a48c520628e314614a2933c718838c2),(1,p 0x659294914a40b1c318818c2),(7,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step124455 : Forces 13 101 11 [1,3,0,0,5,7,0,6,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step124456 : Forces 13 101 11 [1,3,10,0,5,7,0,6,8,9,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step124457 : Forces 13 101 11 [1,3,0,10,5,7,0,6,8,9,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step124458 : Forces 13 101 11 [1,3,0,0,5,7,10,6,8,9,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step124459 : Forces 13 101 11 [1,3,0,0,5,7,0,6,8,9,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68151 : Forces 13 101 10 [1,3,0,0,5,7,0,6,8,9,0,2] [] Required := by
  refine splitGap ?_ step124455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124456⟩, step124457⟩, True.intro⟩, True.intro⟩, step124458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124459⟩, True.intro⟩
  decide +kernel

theorem step124460 : Forces 13 101 11 [1,3,0,0,5,7,0,6,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step124461 : Forces 13 101 11 [1,3,10,0,5,7,0,6,8,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step124462 : Forces 13 101 11 [1,3,0,10,5,7,0,6,8,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step124463 : Forces 13 101 11 [1,3,0,0,5,7,10,6,8,0,9,2] [] Required := by
  refine priced 10004 [(667,p 0xc98a48c520628e294614a29134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step368059 : Forces 13 101 14 [1,3,0,0,5,7,0,6,8,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step436235 : Forces 13 101 16 [1,3,13,0,5,7,0,6,8,10,9,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step436236 : Forces 13 101 16 [1,3,13,15,5,7,0,6,8,10,9,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step436237 : Forces 13 101 16 [1,3,13,0,5,7,15,6,8,10,9,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step413678 : Forces 13 101 15 [1,3,13,0,5,7,0,6,8,10,9,2] [] Required := by
  refine splitGap ?_ step436235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436236⟩, True.intro⟩, True.intro⟩, step436237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368060 : Forces 13 101 14 [1,3,13,0,5,7,0,6,8,10,9,2] [] Required := by
  refine advance 7 9 ?_ step413678
  decide +kernel

theorem step368061 : Forces 13 101 14 [1,3,0,13,5,7,0,6,8,10,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step368062 : Forces 13 101 14 [1,3,0,0,5,7,13,6,8,10,9,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step288134 : Forces 13 101 13 [1,3,0,0,5,7,0,6,8,10,9,2] [] Required := by
  refine splitGap ?_ step368059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368060⟩, step368061⟩, True.intro⟩, True.intro⟩, step368062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198312 : Forces 13 101 12 [1,3,0,0,5,7,0,6,8,10,9,2] [] Required := by
  refine advance 4 6 ?_ step288134
  decide +kernel

theorem step124464 : Forces 13 101 11 [1,3,0,0,5,7,0,6,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step198312
  decide +kernel

theorem step68152 : Forces 13 101 10 [1,3,0,0,5,7,0,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step124460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124461⟩, step124462⟩, True.intro⟩, True.intro⟩, step124463⟩, True.intro⟩, True.intro⟩, step124464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32048 : Forces 13 101 9 [1,3,0,0,5,7,0,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step68147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68148⟩, step68149⟩, True.intro⟩, True.intro⟩, step68150⟩, True.intro⟩, True.intro⟩, step68151⟩, step68152⟩, True.intro⟩
  decide +kernel

theorem step68153 : Forces 13 101 10 [1,3,0,0,5,7,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step68154 : Forces 13 101 10 [1,3,9,0,5,7,0,6,0,8,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68155 : Forces 13 101 10 [1,3,0,9,5,7,0,6,0,8,0,2] [] Required := by
  refine priced 33 [(2,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step68156 : Forces 13 101 10 [1,3,0,0,5,7,9,6,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step124465 : Forces 13 101 11 [1,3,0,0,5,7,0,6,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step124466 : Forces 13 101 11 [1,3,10,0,5,7,0,6,9,8,0,2] [] Required := by
  refine priced 9998 [(323,p 0x19316a18b48c5a0a94730939478c41862083102),(483,p 0x19316a18b48c5a0a92730839468c41862083102),(1775,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step124467 : Forces 13 101 11 [1,3,0,10,5,7,0,6,9,8,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step124468 : Forces 13 101 11 [1,3,0,0,5,7,10,6,9,8,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step124469 : Forces 13 101 11 [1,3,0,0,5,7,0,6,9,8,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68157 : Forces 13 101 10 [1,3,0,0,5,7,0,6,9,8,0,2] [] Required := by
  refine splitGap ?_ step124465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124466⟩, step124467⟩, True.intro⟩, True.intro⟩, step124468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124469⟩, True.intro⟩
  decide +kernel

theorem step124470 : Forces 13 101 11 [1,3,0,0,5,7,0,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step436238 : Forces 13 101 16 [1,3,10,0,5,7,0,6,0,8,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step445871 : Forces 13 101 17 [1,3,10,15,5,7,0,6,0,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445872 : Forces 13 101 17 [1,3,10,15,5,7,16,6,0,8,9,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step445873 : Forces 13 101 17 [1,3,10,15,5,7,0,6,16,8,9,2] [] Required := by
  refine collision 1 5 8 11 33 ?_
  decide +kernel

theorem step436239 : Forces 13 101 16 [1,3,10,15,5,7,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step445871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445872⟩, True.intro⟩, step445873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445874 : Forces 13 101 17 [1,3,10,0,5,7,15,6,0,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step445875 : Forces 13 101 17 [1,3,10,16,5,7,15,6,0,8,9,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step445876 : Forces 13 101 17 [1,3,10,0,5,7,15,6,16,8,9,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step436240 : Forces 13 101 16 [1,3,10,0,5,7,15,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step445874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445877 : Forces 13 101 17 [1,3,10,0,5,7,0,6,15,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step445878 : Forces 13 101 17 [1,3,10,16,5,7,0,6,15,8,9,2] [] Required := by
  refine collision 1 5 8 12 34 ?_
  decide +kernel

theorem step445879 : Forces 13 101 17 [1,3,10,0,5,7,16,6,15,8,9,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step436241 : Forces 13 101 16 [1,3,10,0,5,7,0,6,15,8,9,2] [] Required := by
  refine splitGap ?_ step445877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445878⟩, True.intro⟩, True.intro⟩, step445879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413679 : Forces 13 101 15 [1,3,10,0,5,7,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step436238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436239⟩, True.intro⟩, True.intro⟩, step436240⟩, True.intro⟩, step436241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368063 : Forces 13 101 14 [1,3,10,0,5,7,0,6,0,8,9,2] [] Required := by
  refine advance 0 3 ?_ step413679
  decide +kernel

theorem step288135 : Forces 13 101 13 [1,3,10,0,5,7,0,6,0,8,9,2] [] Required := by
  refine advance 1 3 ?_ step368063
  decide +kernel

theorem step198313 : Forces 13 101 12 [1,3,10,0,5,7,0,6,0,8,9,2] [] Required := by
  refine advance 4 6 ?_ step288135
  decide +kernel

theorem step124471 : Forces 13 101 11 [1,3,10,0,5,7,0,6,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198313
  decide +kernel

theorem step368064 : Forces 13 101 14 [1,3,0,10,5,7,0,6,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step368065 : Forces 13 101 14 [1,3,13,10,5,7,0,6,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368066 : Forces 13 101 14 [1,3,0,10,5,7,13,6,0,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step368067 : Forces 13 101 14 [1,3,0,10,5,7,0,6,13,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step288136 : Forces 13 101 13 [1,3,0,10,5,7,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step368064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368066⟩, True.intro⟩, step368067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198314 : Forces 13 101 12 [1,3,0,10,5,7,0,6,0,8,9,2] [] Required := by
  refine advance 4 6 ?_ step288136
  decide +kernel

theorem step124472 : Forces 13 101 11 [1,3,0,10,5,7,0,6,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198314
  decide +kernel

theorem step124473 : Forces 13 101 11 [1,3,0,0,5,7,10,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step368068 : Forces 13 101 14 [1,3,0,0,5,7,0,6,10,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step368069 : Forces 13 101 14 [1,3,13,0,5,7,0,6,10,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368070 : Forces 13 101 14 [1,3,0,13,5,7,0,6,10,8,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step368071 : Forces 13 101 14 [1,3,0,0,5,7,13,6,10,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step288137 : Forces 13 101 13 [1,3,0,0,5,7,0,6,10,8,9,2] [] Required := by
  refine splitGap ?_ step368068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368069⟩, step368070⟩, True.intro⟩, True.intro⟩, step368071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198315 : Forces 13 101 12 [1,3,0,0,5,7,0,6,10,8,9,2] [] Required := by
  refine advance 4 6 ?_ step288137
  decide +kernel

theorem step124474 : Forces 13 101 11 [1,3,0,0,5,7,0,6,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198315
  decide +kernel

theorem step68158 : Forces 13 101 10 [1,3,0,0,5,7,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step124470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124471⟩, step124472⟩, True.intro⟩, True.intro⟩, step124473⟩, True.intro⟩, step124474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32049 : Forces 13 101 9 [1,3,0,0,5,7,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step68153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68154⟩, step68155⟩, True.intro⟩, True.intro⟩, step68156⟩, True.intro⟩, step68157⟩, True.intro⟩, step68158⟩, True.intro⟩
  decide +kernel

theorem step68159 : Forces 13 101 10 [1,3,0,0,5,7,0,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step68160 : Forces 13 101 10 [1,3,9,0,5,7,0,6,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68161 : Forces 13 101 10 [1,3,0,9,5,7,0,6,0,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step198316 : Forces 13 101 12 [1,3,0,0,5,7,9,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step198317 : Forces 13 101 12 [1,3,11,0,5,7,9,6,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step198318 : Forces 13 101 12 [1,3,0,11,5,7,9,6,0,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step368072 : Forces 13 101 14 [1,3,0,0,5,7,9,6,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step368073 : Forces 13 101 14 [1,3,13,0,5,7,9,6,11,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step368074 : Forces 13 101 14 [1,3,0,13,5,7,9,6,11,0,8,2] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step368075 : Forces 13 101 14 [1,3,0,0,5,7,9,6,11,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step288138 : Forces 13 101 13 [1,3,0,0,5,7,9,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step368072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368073⟩, step368074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198319 : Forces 13 101 12 [1,3,0,0,5,7,9,6,11,0,8,2] [] Required := by
  refine advance 4 6 ?_ step288138
  decide +kernel

theorem step198320 : Forces 13 101 12 [1,3,0,0,5,7,9,6,0,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step124475 : Forces 13 101 11 [1,3,0,0,5,7,9,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step198316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198317⟩, step198318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198319⟩, step198320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68162 : Forces 13 101 10 [1,3,0,0,5,7,9,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124475
  decide +kernel

theorem step198321 : Forces 13 101 12 [1,3,0,0,5,7,0,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step198322 : Forces 13 101 12 [1,3,11,0,5,7,0,6,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step198323 : Forces 13 101 12 [1,3,0,11,5,7,0,6,9,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step368076 : Forces 13 101 14 [1,3,0,0,5,7,11,6,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step368077 : Forces 13 101 14 [1,3,13,0,5,7,11,6,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step368078 : Forces 13 101 14 [1,3,0,13,5,7,11,6,9,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step368079 : Forces 13 101 14 [1,3,0,0,5,7,11,6,9,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step288139 : Forces 13 101 13 [1,3,0,0,5,7,11,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step368076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368077⟩, step368078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198324 : Forces 13 101 12 [1,3,0,0,5,7,11,6,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step288139
  decide +kernel

theorem step368080 : Forces 13 101 14 [1,3,0,0,5,7,0,6,9,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step413680 : Forces 13 101 15 [1,3,13,0,5,7,0,6,9,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step413681 : Forces 13 101 15 [1,3,13,14,5,7,0,6,9,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step413682 : Forces 13 101 15 [1,3,13,0,5,7,14,6,9,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step368081 : Forces 13 101 14 [1,3,13,0,5,7,0,6,9,11,8,2] [] Required := by
  refine splitGap ?_ step413680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413681⟩, True.intro⟩, True.intro⟩, step413682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413683 : Forces 13 101 15 [1,3,0,13,5,7,0,6,9,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413684 : Forces 13 101 15 [1,3,14,13,5,7,0,6,9,11,8,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step413685 : Forces 13 101 15 [1,3,0,13,5,7,14,6,9,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step368082 : Forces 13 101 14 [1,3,0,13,5,7,0,6,9,11,8,2] [] Required := by
  refine splitGap ?_ step413683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368083 : Forces 13 101 14 [1,3,0,0,5,7,13,6,9,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step288140 : Forces 13 101 13 [1,3,0,0,5,7,0,6,9,11,8,2] [] Required := by
  refine splitGap ?_ step368080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368081⟩, step368082⟩, True.intro⟩, True.intro⟩, step368083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198325 : Forces 13 101 12 [1,3,0,0,5,7,0,6,9,11,8,2] [] Required := by
  refine advance 4 6 ?_ step288140
  decide +kernel

theorem step124476 : Forces 13 101 11 [1,3,0,0,5,7,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step198321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198322⟩, step198323⟩, True.intro⟩, True.intro⟩, step198324⟩, True.intro⟩, True.intro⟩, step198325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68163 : Forces 13 101 10 [1,3,0,0,5,7,0,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124476
  decide +kernel

theorem step198326 : Forces 13 101 12 [1,3,0,0,5,7,0,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step368084 : Forces 13 101 14 [1,3,11,0,5,7,0,6,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step368085 : Forces 13 101 14 [1,3,11,13,5,7,0,6,0,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step368086 : Forces 13 101 14 [1,3,11,0,5,7,13,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step368087 : Forces 13 101 14 [1,3,11,0,5,7,0,6,13,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step288141 : Forces 13 101 13 [1,3,11,0,5,7,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step368084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368085⟩, True.intro⟩, True.intro⟩, step368086⟩, True.intro⟩, step368087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198327 : Forces 13 101 12 [1,3,11,0,5,7,0,6,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step288141
  decide +kernel

theorem step368088 : Forces 13 101 14 [1,3,0,11,5,7,0,6,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step368089 : Forces 13 101 14 [1,3,13,11,5,7,0,6,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368090 : Forces 13 101 14 [1,3,0,11,5,7,13,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step368091 : Forces 13 101 14 [1,3,0,11,5,7,0,6,13,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step288142 : Forces 13 101 13 [1,3,0,11,5,7,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step368088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368090⟩, True.intro⟩, step368091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198328 : Forces 13 101 12 [1,3,0,11,5,7,0,6,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step288142
  decide +kernel

theorem step198329 : Forces 13 101 12 [1,3,0,0,5,7,11,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step198330 : Forces 13 101 12 [1,3,0,0,5,7,0,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step124477 : Forces 13 101 11 [1,3,0,0,5,7,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step198326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198327⟩, step198328⟩, True.intro⟩, True.intro⟩, step198329⟩, True.intro⟩, step198330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68164 : Forces 13 101 10 [1,3,0,0,5,7,0,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step124477
  decide +kernel

theorem step32050 : Forces 13 101 9 [1,3,0,0,5,7,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step68159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68160⟩, step68161⟩, True.intro⟩, True.intro⟩, step68162⟩, True.intro⟩, step68163⟩, step68164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14414 : Forces 13 101 8 [1,3,0,0,5,7,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step32044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32045⟩, step32046⟩, True.intro⟩, True.intro⟩, step32047⟩, True.intro⟩, step32048⟩, step32049⟩, step32050⟩, True.intro⟩
  decide +kernel

end Pure13L101
