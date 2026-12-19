import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97095 : Forces 13 101 10 [3,1,0,0,0,0,0,8,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step97096 : Forces 13 101 10 [3,1,9,0,0,0,0,8,6,0,5,2] [] Required := by
  refine priced 10000 [(588,p 0x32629231482699e68a41852082902),(1177,p 0x192949226962108),(3529,p 0x1e6962108)] ?_
  decide +kernel

theorem step162762 : Forces 13 101 11 [3,1,0,9,0,0,0,8,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step162763 : Forces 13 101 11 [3,1,10,9,0,0,0,8,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step249189 : Forces 13 101 12 [3,1,0,9,10,0,0,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step249190 : Forces 13 101 12 [3,1,11,9,10,0,0,8,6,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a4134473143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step346362 : Forces 13 101 13 [3,1,0,9,10,11,0,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346363 : Forces 13 101 13 [3,1,12,9,10,11,0,8,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step402639 : Forces 13 101 14 [3,1,0,9,10,11,12,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402640 : Forces 13 101 14 [3,1,13,9,10,11,12,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402641 : Forces 13 101 14 [3,1,0,9,10,11,12,8,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step346364 : Forces 13 101 13 [3,1,0,9,10,11,12,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step402639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346365 : Forces 13 101 13 [3,1,0,9,10,11,0,8,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step249191 : Forces 13 101 12 [3,1,0,9,10,11,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346364⟩, True.intro⟩, True.intro⟩, step346365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249192 : Forces 13 101 12 [3,1,0,9,10,0,11,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step249193 : Forces 13 101 12 [3,1,0,9,10,0,0,8,6,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step162764 : Forces 13 101 11 [3,1,0,9,10,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step249189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249190⟩, True.intro⟩, True.intro⟩, step249191⟩, step249192⟩, True.intro⟩, True.intro⟩, step249193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249194 : Forces 13 101 12 [3,1,0,9,0,10,0,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249195 : Forces 13 101 12 [3,1,11,9,0,10,0,8,6,0,5,2] [] Required := by
  refine priced 10001 [(909,p 0xc98a48c520992730f18a40a51852882942),(455,p 0xc94a49320e61a2948),(1363,p 0x739c294a)] ?_
  decide +kernel

theorem step346366 : Forces 13 101 13 [3,1,0,9,11,10,0,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346367 : Forces 13 101 13 [3,1,12,9,11,10,0,8,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step346368 : Forces 13 101 13 [3,1,0,9,11,10,12,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step346369 : Forces 13 101 13 [3,1,0,9,11,10,0,8,6,12,5,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step249196 : Forces 13 101 12 [3,1,0,9,11,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346368⟩, True.intro⟩, True.intro⟩, step346369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346370 : Forces 13 101 13 [3,1,0,9,0,10,11,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346371 : Forces 13 101 13 [3,1,12,9,0,10,11,8,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step346372 : Forces 13 101 13 [3,1,0,9,12,10,11,8,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step346373 : Forces 13 101 13 [3,1,0,9,0,10,11,8,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step249197 : Forces 13 101 12 [3,1,0,9,0,10,11,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346371⟩, True.intro⟩, step346372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249198 : Forces 13 101 12 [3,1,0,9,0,10,0,8,6,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162765 : Forces 13 101 11 [3,1,0,9,0,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step249194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249195⟩, True.intro⟩, step249196⟩, True.intro⟩, step249197⟩, True.intro⟩, True.intro⟩, step249198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249199 : Forces 13 101 12 [3,1,0,9,0,0,10,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step249200 : Forces 13 101 12 [3,1,11,9,0,0,10,8,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step346374 : Forces 13 101 13 [3,1,0,9,11,0,10,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step346375 : Forces 13 101 13 [3,1,12,9,11,0,10,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c73143188),(2,p 0x318c)] ?_
  decide +kernel

theorem step402642 : Forces 13 101 14 [3,1,0,9,11,12,10,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402643 : Forces 13 101 14 [3,1,13,9,11,12,10,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402644 : Forces 13 101 14 [3,1,0,9,11,12,10,8,6,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step346376 : Forces 13 101 13 [3,1,0,9,11,12,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step402642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346377 : Forces 13 101 13 [3,1,0,9,11,0,10,8,6,12,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step249201 : Forces 13 101 12 [3,1,0,9,11,0,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346375⟩, True.intro⟩, True.intro⟩, step346376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346378 : Forces 13 101 13 [3,1,0,9,0,11,10,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346379 : Forces 13 101 13 [3,1,12,9,0,11,10,8,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step346380 : Forces 13 101 13 [3,1,0,9,12,11,10,8,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step346381 : Forces 13 101 13 [3,1,0,9,0,11,10,8,6,12,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step249202 : Forces 13 101 12 [3,1,0,9,0,11,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346379⟩, True.intro⟩, step346380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249203 : Forces 13 101 12 [3,1,0,9,0,0,10,8,6,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162766 : Forces 13 101 11 [3,1,0,9,0,0,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step249199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249200⟩, True.intro⟩, step249201⟩, step249202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162767 : Forces 13 101 11 [3,1,0,9,0,0,0,8,6,10,5,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step97097 : Forces 13 101 10 [3,1,0,9,0,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step162762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162763⟩, True.intro⟩, step162764⟩, step162765⟩, step162766⟩, True.intro⟩, True.intro⟩, step162767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162768 : Forces 13 101 11 [3,1,0,0,9,0,0,8,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step162769 : Forces 13 101 11 [3,1,10,0,9,0,0,8,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step249204 : Forces 13 101 12 [3,1,0,10,9,0,0,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step249205 : Forces 13 101 12 [3,1,11,10,9,0,0,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134473143188),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step346382 : Forces 13 101 13 [3,1,0,10,9,11,0,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346383 : Forces 13 101 13 [3,1,12,10,9,11,0,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step346384 : Forces 13 101 13 [3,1,0,10,9,11,12,8,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step346385 : Forces 13 101 13 [3,1,0,10,9,11,0,8,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step249206 : Forces 13 101 12 [3,1,0,10,9,11,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346384⟩, True.intro⟩, True.intro⟩, step346385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249207 : Forces 13 101 12 [3,1,0,10,9,0,11,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step249208 : Forces 13 101 12 [3,1,0,10,9,0,0,8,6,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step162770 : Forces 13 101 11 [3,1,0,10,9,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step249204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249205⟩, True.intro⟩, True.intro⟩, step249206⟩, step249207⟩, True.intro⟩, True.intro⟩, step249208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249209 : Forces 13 101 12 [3,1,0,0,9,10,0,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step249210 : Forces 13 101 12 [3,1,11,0,9,10,0,8,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step346386 : Forces 13 101 13 [3,1,0,11,9,10,0,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step444213 : Forces 13 101 16 [3,1,12,11,9,10,0,8,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444214 : Forces 13 101 16 [3,1,12,11,9,10,15,8,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step444215 : Forces 13 101 16 [3,1,12,11,9,10,0,8,6,15,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step431511 : Forces 13 101 15 [3,1,12,11,9,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step444213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444214⟩, True.intro⟩, True.intro⟩, step444215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402645 : Forces 13 101 14 [3,1,12,11,9,10,0,8,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step431511
  decide +kernel

theorem step346387 : Forces 13 101 13 [3,1,12,11,9,10,0,8,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402645
  decide +kernel

theorem step346388 : Forces 13 101 13 [3,1,0,11,9,10,12,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step346389 : Forces 13 101 13 [3,1,0,11,9,10,0,8,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step249211 : Forces 13 101 12 [3,1,0,11,9,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346388⟩, True.intro⟩, True.intro⟩, step346389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249212 : Forces 13 101 12 [3,1,0,0,9,10,11,8,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step249213 : Forces 13 101 12 [3,1,0,0,9,10,0,8,6,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step162771 : Forces 13 101 11 [3,1,0,0,9,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step249209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249210⟩, step249211⟩, True.intro⟩, True.intro⟩, step249212⟩, True.intro⟩, True.intro⟩, step249213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249214 : Forces 13 101 12 [3,1,0,0,9,0,10,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step249215 : Forces 13 101 12 [3,1,11,0,9,0,10,8,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step346390 : Forces 13 101 13 [3,1,0,11,9,0,10,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step346391 : Forces 13 101 13 [3,1,12,11,9,0,10,8,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step402646 : Forces 13 101 14 [3,1,0,11,9,12,10,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402647 : Forces 13 101 14 [3,1,13,11,9,12,10,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402648 : Forces 13 101 14 [3,1,0,11,9,12,10,8,6,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step346392 : Forces 13 101 13 [3,1,0,11,9,12,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step402646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346393 : Forces 13 101 13 [3,1,0,11,9,0,10,8,6,12,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step249216 : Forces 13 101 12 [3,1,0,11,9,0,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346391⟩, True.intro⟩, True.intro⟩, step346392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346394 : Forces 13 101 13 [3,1,0,0,9,11,10,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444216 : Forces 13 101 16 [3,1,12,0,9,11,10,8,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444217 : Forces 13 101 16 [3,1,12,15,9,11,10,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step444218 : Forces 13 101 16 [3,1,12,0,9,11,10,8,6,15,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step431512 : Forces 13 101 15 [3,1,12,0,9,11,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step444216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402649 : Forces 13 101 14 [3,1,12,0,9,11,10,8,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step431512
  decide +kernel

theorem step346395 : Forces 13 101 13 [3,1,12,0,9,11,10,8,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402649
  decide +kernel

theorem step346396 : Forces 13 101 13 [3,1,0,12,9,11,10,8,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step346397 : Forces 13 101 13 [3,1,0,0,9,11,10,8,6,12,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step249217 : Forces 13 101 12 [3,1,0,0,9,11,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346395⟩, step346396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249218 : Forces 13 101 12 [3,1,0,0,9,0,10,8,6,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162772 : Forces 13 101 11 [3,1,0,0,9,0,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step249214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249215⟩, step249216⟩, True.intro⟩, step249217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162773 : Forces 13 101 11 [3,1,0,0,9,0,0,8,6,10,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step97098 : Forces 13 101 10 [3,1,0,0,9,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step162768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162769⟩, step162770⟩, True.intro⟩, step162771⟩, step162772⟩, True.intro⟩, True.intro⟩, step162773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162774 : Forces 13 101 11 [3,1,0,0,0,9,0,8,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step162775 : Forces 13 101 11 [3,1,10,0,0,9,0,8,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step249219 : Forces 13 101 12 [3,1,0,10,0,9,0,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249220 : Forces 13 101 12 [3,1,11,10,0,9,0,8,6,0,5,2] [] Required := by
  refine priced 25 [(2,p 0xc98a48c520992730f18a40a51852882942),(1,p 0x19314914a41320e61a2948),(6,p 0x739c294a)] ?_
  decide +kernel

theorem step346398 : Forces 13 101 13 [3,1,0,10,11,9,0,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step444219 : Forces 13 101 16 [3,1,12,10,11,9,0,8,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444220 : Forces 13 101 16 [3,1,12,10,11,9,15,8,6,0,5,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step444221 : Forces 13 101 16 [3,1,12,10,11,9,0,8,6,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step431513 : Forces 13 101 15 [3,1,12,10,11,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step444219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444220⟩, True.intro⟩, True.intro⟩, step444221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402650 : Forces 13 101 14 [3,1,12,10,11,9,0,8,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step431513
  decide +kernel

theorem step346399 : Forces 13 101 13 [3,1,12,10,11,9,0,8,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402650
  decide +kernel

theorem step346400 : Forces 13 101 13 [3,1,0,10,11,9,12,8,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step346401 : Forces 13 101 13 [3,1,0,10,11,9,0,8,6,12,5,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step249221 : Forces 13 101 12 [3,1,0,10,11,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346400⟩, True.intro⟩, True.intro⟩, step346401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346402 : Forces 13 101 13 [3,1,0,10,0,9,11,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step444222 : Forces 13 101 16 [3,1,12,10,0,9,11,8,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step444223 : Forces 13 101 16 [3,1,12,10,15,9,11,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step444224 : Forces 13 101 16 [3,1,12,10,0,9,11,8,6,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step431514 : Forces 13 101 15 [3,1,12,10,0,9,11,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step444222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402651 : Forces 13 101 14 [3,1,12,10,0,9,11,8,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step431514
  decide +kernel

theorem step346403 : Forces 13 101 13 [3,1,12,10,0,9,11,8,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402651
  decide +kernel

theorem step402652 : Forces 13 101 14 [3,1,0,10,12,9,11,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402653 : Forces 13 101 14 [3,1,13,10,12,9,11,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402654 : Forces 13 101 14 [3,1,0,10,12,9,11,8,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step346404 : Forces 13 101 13 [3,1,0,10,12,9,11,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step402652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346405 : Forces 13 101 13 [3,1,0,10,0,9,11,8,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step249222 : Forces 13 101 12 [3,1,0,10,0,9,11,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346403⟩, True.intro⟩, step346404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249223 : Forces 13 101 12 [3,1,0,10,0,9,0,8,6,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162776 : Forces 13 101 11 [3,1,0,10,0,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step249219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249220⟩, True.intro⟩, step249221⟩, True.intro⟩, step249222⟩, True.intro⟩, True.intro⟩, step249223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249224 : Forces 13 101 12 [3,1,0,0,10,9,0,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step249225 : Forces 13 101 12 [3,1,11,0,10,9,0,8,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step346406 : Forces 13 101 13 [3,1,0,11,10,9,0,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step444225 : Forces 13 101 16 [3,1,12,11,10,9,0,8,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444226 : Forces 13 101 16 [3,1,12,11,10,9,15,8,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step444227 : Forces 13 101 16 [3,1,12,11,10,9,0,8,6,15,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step431515 : Forces 13 101 15 [3,1,12,11,10,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step444225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444226⟩, True.intro⟩, True.intro⟩, step444227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402655 : Forces 13 101 14 [3,1,12,11,10,9,0,8,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step431515
  decide +kernel

theorem step346407 : Forces 13 101 13 [3,1,12,11,10,9,0,8,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402655
  decide +kernel

theorem step346408 : Forces 13 101 13 [3,1,0,11,10,9,12,8,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step346409 : Forces 13 101 13 [3,1,0,11,10,9,0,8,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step249226 : Forces 13 101 12 [3,1,0,11,10,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346408⟩, True.intro⟩, True.intro⟩, step346409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249227 : Forces 13 101 12 [3,1,0,0,10,9,11,8,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step249228 : Forces 13 101 12 [3,1,0,0,10,9,0,8,6,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step162777 : Forces 13 101 11 [3,1,0,0,10,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step249224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249225⟩, step249226⟩, True.intro⟩, True.intro⟩, step249227⟩, True.intro⟩, True.intro⟩, step249228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249229 : Forces 13 101 12 [3,1,0,0,0,9,10,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step249230 : Forces 13 101 12 [3,1,11,0,0,9,10,8,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step346410 : Forces 13 101 13 [3,1,0,11,0,9,10,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346411 : Forces 13 101 13 [3,1,12,11,0,9,10,8,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step402656 : Forces 13 101 14 [3,1,0,11,12,9,10,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402657 : Forces 13 101 14 [3,1,13,11,12,9,10,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402658 : Forces 13 101 14 [3,1,0,11,12,9,10,8,6,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step346412 : Forces 13 101 13 [3,1,0,11,12,9,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step402656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346413 : Forces 13 101 13 [3,1,0,11,0,9,10,8,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249231 : Forces 13 101 12 [3,1,0,11,0,9,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346411⟩, True.intro⟩, step346412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346414 : Forces 13 101 13 [3,1,0,0,11,9,10,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444228 : Forces 13 101 16 [3,1,12,0,11,9,10,8,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444229 : Forces 13 101 16 [3,1,12,15,11,9,10,8,6,0,5,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step444230 : Forces 13 101 16 [3,1,12,0,11,9,10,8,6,15,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step431516 : Forces 13 101 15 [3,1,12,0,11,9,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step444228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402659 : Forces 13 101 14 [3,1,12,0,11,9,10,8,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step431516
  decide +kernel

theorem step346415 : Forces 13 101 13 [3,1,12,0,11,9,10,8,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402659
  decide +kernel

theorem step402660 : Forces 13 101 14 [3,1,0,12,11,9,10,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402661 : Forces 13 101 14 [3,1,13,12,11,9,10,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402662 : Forces 13 101 14 [3,1,0,12,11,9,10,8,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step346416 : Forces 13 101 13 [3,1,0,12,11,9,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step402660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346417 : Forces 13 101 13 [3,1,0,0,11,9,10,8,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249232 : Forces 13 101 12 [3,1,0,0,11,9,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346415⟩, step346416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249233 : Forces 13 101 12 [3,1,0,0,0,9,10,8,6,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162778 : Forces 13 101 11 [3,1,0,0,0,9,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step249229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249230⟩, step249231⟩, step249232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162779 : Forces 13 101 11 [3,1,0,0,0,9,0,8,6,10,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97099 : Forces 13 101 10 [3,1,0,0,0,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step162774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162775⟩, step162776⟩, step162777⟩, True.intro⟩, step162778⟩, True.intro⟩, True.intro⟩, step162779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162780 : Forces 13 101 11 [3,1,0,0,0,0,9,8,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step162781 : Forces 13 101 11 [3,1,10,0,0,0,9,8,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step249234 : Forces 13 101 12 [3,1,0,10,0,0,9,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step249235 : Forces 13 101 12 [3,1,11,10,0,0,9,8,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98a48a5207962948),(7142,p 0x1a294a)] ?_
  decide +kernel

theorem step346418 : Forces 13 101 13 [3,1,0,10,11,0,9,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step346419 : Forces 13 101 13 [3,1,12,10,11,0,9,8,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step346420 : Forces 13 101 13 [3,1,0,10,11,12,9,8,6,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step346421 : Forces 13 101 13 [3,1,0,10,11,0,9,8,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step249236 : Forces 13 101 12 [3,1,0,10,11,0,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346419⟩, True.intro⟩, True.intro⟩, step346420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346422 : Forces 13 101 13 [3,1,0,10,0,11,9,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346423 : Forces 13 101 13 [3,1,12,10,0,11,9,8,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step346424 : Forces 13 101 13 [3,1,0,10,12,11,9,8,6,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step346425 : Forces 13 101 13 [3,1,0,10,0,11,9,8,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step249237 : Forces 13 101 12 [3,1,0,10,0,11,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346423⟩, True.intro⟩, step346424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249238 : Forces 13 101 12 [3,1,0,10,0,0,9,8,6,11,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step162782 : Forces 13 101 11 [3,1,0,10,0,0,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step249234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249235⟩, True.intro⟩, step249236⟩, step249237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249239 : Forces 13 101 12 [3,1,0,0,10,0,9,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step249240 : Forces 13 101 12 [3,1,11,0,10,0,9,8,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step346426 : Forces 13 101 13 [3,1,0,11,10,0,9,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step346427 : Forces 13 101 13 [3,1,12,11,10,0,9,8,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step346428 : Forces 13 101 13 [3,1,0,11,10,12,9,8,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step346429 : Forces 13 101 13 [3,1,0,11,10,0,9,8,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step249241 : Forces 13 101 12 [3,1,0,11,10,0,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346427⟩, True.intro⟩, True.intro⟩, step346428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346430 : Forces 13 101 13 [3,1,0,0,10,11,9,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444231 : Forces 13 101 16 [3,1,12,0,10,11,9,8,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444232 : Forces 13 101 16 [3,1,12,15,10,11,9,8,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step444233 : Forces 13 101 16 [3,1,12,0,10,11,9,8,6,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step431517 : Forces 13 101 15 [3,1,12,0,10,11,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step444231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402663 : Forces 13 101 14 [3,1,12,0,10,11,9,8,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step431517
  decide +kernel

theorem step346431 : Forces 13 101 13 [3,1,12,0,10,11,9,8,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402663
  decide +kernel

theorem step402664 : Forces 13 101 14 [3,1,0,12,10,11,9,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402665 : Forces 13 101 14 [3,1,13,12,10,11,9,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402666 : Forces 13 101 14 [3,1,0,12,10,11,9,8,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step346432 : Forces 13 101 13 [3,1,0,12,10,11,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step402664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346433 : Forces 13 101 13 [3,1,0,0,10,11,9,8,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step249242 : Forces 13 101 12 [3,1,0,0,10,11,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346431⟩, step346432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249243 : Forces 13 101 12 [3,1,0,0,10,0,9,8,6,11,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step162783 : Forces 13 101 11 [3,1,0,0,10,0,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step249239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249240⟩, step249241⟩, True.intro⟩, step249242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249244 : Forces 13 101 12 [3,1,0,0,0,10,9,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step249245 : Forces 13 101 12 [3,1,11,0,0,10,9,8,6,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x32629229481e58841842082102),(1,p 0x294a1a2108),(2,p 0x162108)] ?_
  decide +kernel

theorem step346434 : Forces 13 101 13 [3,1,0,11,0,10,9,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346435 : Forces 13 101 13 [3,1,12,11,0,10,9,8,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step346436 : Forces 13 101 13 [3,1,0,11,12,10,9,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step346437 : Forces 13 101 13 [3,1,0,11,0,10,9,8,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249246 : Forces 13 101 12 [3,1,0,11,0,10,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346435⟩, True.intro⟩, step346436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346438 : Forces 13 101 13 [3,1,0,0,11,10,9,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444234 : Forces 13 101 16 [3,1,12,0,11,10,9,8,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444235 : Forces 13 101 16 [3,1,12,15,11,10,9,8,6,0,5,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step444236 : Forces 13 101 16 [3,1,12,0,11,10,9,8,6,15,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step431518 : Forces 13 101 15 [3,1,12,0,11,10,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step444234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402667 : Forces 13 101 14 [3,1,12,0,11,10,9,8,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step431518
  decide +kernel

theorem step346439 : Forces 13 101 13 [3,1,12,0,11,10,9,8,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402667
  decide +kernel

theorem step346440 : Forces 13 101 13 [3,1,0,12,11,10,9,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step346441 : Forces 13 101 13 [3,1,0,0,11,10,9,8,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249247 : Forces 13 101 12 [3,1,0,0,11,10,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step346438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346439⟩, step346440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249248 : Forces 13 101 12 [3,1,0,0,0,10,9,8,6,11,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step162784 : Forces 13 101 11 [3,1,0,0,0,10,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step249244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249245⟩, step249246⟩, step249247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162785 : Forces 13 101 11 [3,1,0,0,0,0,9,8,6,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step97100 : Forces 13 101 10 [3,1,0,0,0,0,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step162780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162781⟩, step162782⟩, step162783⟩, step162784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97101 : Forces 13 101 10 [3,1,0,0,0,0,0,8,6,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step47237 : Forces 13 101 9 [3,1,0,0,0,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step97095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97096⟩, step97097⟩, step97098⟩, step97099⟩, step97100⟩, True.intro⟩, True.intro⟩, step97101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47238 : Forces 13 101 9 [3,1,0,0,0,0,0,0,6,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step9219 : Forces 13 101 7 [3,1,0,0,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x2689e69648e18c4),(1,p 0x2689e6962108)] ?_
  decide +kernel

theorem step249 : Forces 13 101 4 [0,1,3,0,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(251,p 0x65965955344d18830c410b),(171,p 0x6596594d344d18830c410b),(251,p 0x6596554d13cb14830a410b),(164,p 0x6596534d13cb14830a4109),(178,p 0x6595534d13cb1083084109),(98,p 0x65955345134b1083084109),(7,p 0x65955345134b1083084107),(171,p 0x6595534513491083084107),(181,p 0xcb2aa689e6884207),(101,p 0xcb29a689e6884207),(4,p 0x32ca68a278c5287),(177,p 0x32ba68a278c5287),(321,p 0x62d625291e68a5287),(1988,p 0x3)] ?_
  decide +kernel

theorem step1062 : Forces 13 101 5 [0,1,0,3,0,0,0,0,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x6596594d344729058a310b),(1,p 0x6596534d13c62904883109),(1,p 0x6594d344f3452903863107),(6,p 0x3)] ?_
  decide +kernel

theorem step9220 : Forces 13 101 7 [4,1,0,3,0,0,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca69a239482c518828c2),(1,p 0x32cb29a689e314824418820c2),(1,p 0x32ca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step9221 : Forces 13 101 7 [4,1,6,3,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x196596534d11ca40a51852882942),(1,p 0x32cb29a689e3148),(1,p 0x32ca69a279a2948)] ?_
  decide +kernel

theorem step9222 : Forces 13 101 7 [4,1,0,3,6,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(179,p 0x196596554c8314418834618828c2),(357,p 0x1965965344831439882c518828c2),(178,p 0x1965955344831439882c518828c2),(357,p 0x1965955344731439882c518828c2),(1072,p 0x32aa689e318c),(178,p 0x19294a2239ce)] ?_
  decide +kernel

end Pure13L101
