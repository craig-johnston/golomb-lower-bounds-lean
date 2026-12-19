import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35354 : Forces 13 101 9 [1,0,0,3,0,0,5,0,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32c9283934472905962882),(1,p 0x3299283913c62904922082),(1,p 0x26990838f34529038e1882)] ?_
  decide +kernel

theorem step135138 : Forces 13 101 11 [1,8,0,3,0,0,5,0,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step135139 : Forces 13 101 11 [1,8,10,3,0,0,5,0,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step135140 : Forces 13 101 11 [1,8,0,3,10,0,5,0,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step304175 : Forces 13 101 13 [1,8,0,3,0,10,5,0,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step304176 : Forces 13 101 13 [1,8,12,3,0,10,5,0,0,7,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step304177 : Forces 13 101 13 [1,8,0,3,12,10,5,0,0,7,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step418454 : Forces 13 101 15 [1,8,0,3,0,10,5,12,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418455 : Forces 13 101 15 [1,8,14,3,0,10,5,12,0,7,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step418456 : Forces 13 101 15 [1,8,0,3,14,10,5,12,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step418457 : Forces 13 101 15 [1,8,0,3,0,10,5,12,14,7,4,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step377458 : Forces 13 101 14 [1,8,0,3,0,10,5,12,0,7,4,2] [] Required := by
  refine splitGap ?_ step418454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418455⟩, True.intro⟩, step418456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304178 : Forces 13 101 13 [1,8,0,3,0,10,5,12,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step377458
  decide +kernel

theorem step418458 : Forces 13 101 15 [1,8,0,3,0,10,5,0,12,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step418459 : Forces 13 101 15 [1,8,14,3,0,10,5,0,12,7,4,2] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step446689 : Forces 13 101 17 [1,8,0,3,14,10,5,0,12,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step446690 : Forces 13 101 17 [1,8,16,3,14,10,5,0,12,7,4,2] [] Required := by
  refine collision 0 3 8 12 25 ?_
  decide +kernel

theorem step450676 : Forces 13 101 19 [1,8,0,3,14,10,5,16,12,7,4,2] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450677 : Forces 13 101 19 [1,8,18,3,14,10,5,16,12,7,4,2] [] Required := by
  refine collision 2 5 7 10 35 ?_
  decide +kernel

theorem step449917 : Forces 13 101 18 [1,8,0,3,14,10,5,16,12,7,4,2] [] Required := by
  refine splitGap ?_ step450676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446691 : Forces 13 101 17 [1,8,0,3,14,10,5,16,12,7,4,2] [] Required := by
  refine advance 3 5 ?_ step449917
  decide +kernel

theorem step438599 : Forces 13 101 16 [1,8,0,3,14,10,5,0,12,7,4,2] [] Required := by
  refine splitGap ?_ step446689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418460 : Forces 13 101 15 [1,8,0,3,14,10,5,0,12,7,4,2] [] Required := by
  refine advance 5 7 ?_ step438599
  decide +kernel

theorem step418461 : Forces 13 101 15 [1,8,0,3,0,10,5,14,12,7,4,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step377459 : Forces 13 101 14 [1,8,0,3,0,10,5,0,12,7,4,2] [] Required := by
  refine splitGap ?_ step418458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418459⟩, True.intro⟩, step418460⟩, True.intro⟩, True.intro⟩, step418461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304179 : Forces 13 101 13 [1,8,0,3,0,10,5,0,12,7,4,2] [] Required := by
  refine advance 9 12 ?_ step377459
  decide +kernel

theorem step211612 : Forces 13 101 12 [1,8,0,3,0,10,5,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step304175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304176⟩, True.intro⟩, step304177⟩, True.intro⟩, True.intro⟩, step304178⟩, step304179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135141 : Forces 13 101 11 [1,8,0,3,0,10,5,0,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step211612
  decide +kernel

theorem step304180 : Forces 13 101 13 [1,8,0,3,0,0,5,10,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step304181 : Forces 13 101 13 [1,8,12,3,0,0,5,10,0,7,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step304182 : Forces 13 101 13 [1,8,0,3,12,0,5,10,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step418462 : Forces 13 101 15 [1,8,0,3,0,12,5,10,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418463 : Forces 13 101 15 [1,8,14,3,0,12,5,10,0,7,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step418464 : Forces 13 101 15 [1,8,0,3,14,12,5,10,0,7,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step418465 : Forces 13 101 15 [1,8,0,3,0,12,5,10,14,7,4,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step377460 : Forces 13 101 14 [1,8,0,3,0,12,5,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step418462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418463⟩, True.intro⟩, step418464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304183 : Forces 13 101 13 [1,8,0,3,0,12,5,10,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step377460
  decide +kernel

theorem step304184 : Forces 13 101 13 [1,8,0,3,0,0,5,10,12,7,4,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step211613 : Forces 13 101 12 [1,8,0,3,0,0,5,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step304180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304181⟩, True.intro⟩, step304182⟩, step304183⟩, True.intro⟩, True.intro⟩, step304184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135142 : Forces 13 101 11 [1,8,0,3,0,0,5,10,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step211613
  decide +kernel

theorem step304185 : Forces 13 101 13 [1,8,0,3,0,0,5,0,10,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step304186 : Forces 13 101 13 [1,8,12,3,0,0,5,0,10,7,4,2] [] Required := by
  refine collision 1 4 8 12 23 ?_
  decide +kernel

theorem step418466 : Forces 13 101 15 [1,8,0,3,12,0,5,0,10,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step418467 : Forces 13 101 15 [1,8,14,3,12,0,5,0,10,7,4,2] [] Required := by
  refine collision 0 3 8 12 23 ?_
  decide +kernel

theorem step446692 : Forces 13 101 17 [1,8,0,3,12,14,5,0,10,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step446693 : Forces 13 101 17 [1,8,16,3,12,14,5,0,10,7,4,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step446694 : Forces 13 101 17 [1,8,0,3,12,14,5,16,10,7,4,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step438600 : Forces 13 101 16 [1,8,0,3,12,14,5,0,10,7,4,2] [] Required := by
  refine splitGap ?_ step446692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418468 : Forces 13 101 15 [1,8,0,3,12,14,5,0,10,7,4,2] [] Required := by
  refine advance 3 5 ?_ step438600
  decide +kernel

theorem step418469 : Forces 13 101 15 [1,8,0,3,12,0,5,14,10,7,4,2] [] Required := by
  refine priced 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step377461 : Forces 13 101 14 [1,8,0,3,12,0,5,0,10,7,4,2] [] Required := by
  refine splitGap ?_ step418466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418467⟩, True.intro⟩, True.intro⟩, step418468⟩, True.intro⟩, step418469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304187 : Forces 13 101 13 [1,8,0,3,12,0,5,0,10,7,4,2] [] Required := by
  refine advance 9 12 ?_ step377461
  decide +kernel

theorem step304188 : Forces 13 101 13 [1,8,0,3,0,12,5,0,10,7,4,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step304189 : Forces 13 101 13 [1,8,0,3,0,0,5,12,10,7,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step211614 : Forces 13 101 12 [1,8,0,3,0,0,5,0,10,7,4,2] [] Required := by
  refine splitGap ?_ step304185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304186⟩, True.intro⟩, step304187⟩, step304188⟩, True.intro⟩, step304189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135143 : Forces 13 101 11 [1,8,0,3,0,0,5,0,10,7,4,2] [] Required := by
  refine advance 9 11 ?_ step211614
  decide +kernel

theorem step75276 : Forces 13 101 10 [1,8,0,3,0,0,5,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step135138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135139⟩, True.intro⟩, step135140⟩, step135141⟩, True.intro⟩, step135142⟩, step135143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35355 : Forces 13 101 9 [1,8,0,3,0,0,5,0,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step75276
  decide +kernel

theorem step35356 : Forces 13 101 9 [1,0,8,3,0,0,5,0,0,7,4,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step35357 : Forces 13 101 9 [1,0,0,3,8,0,5,0,0,7,4,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step35358 : Forces 13 101 9 [1,0,0,3,0,8,5,0,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step35359 : Forces 13 101 9 [1,0,0,3,0,0,5,8,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step35360 : Forces 13 101 9 [1,0,0,3,0,0,5,0,8,7,4,2] [] Required := by
  refine priced 2 [(1,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step15807 : Forces 13 101 8 [1,0,0,3,0,0,5,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step35354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35355⟩, step35356⟩, True.intro⟩, step35357⟩, step35358⟩, True.intro⟩, step35359⟩, step35360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15808 : Forces 13 101 8 [1,0,0,3,0,0,0,5,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

end Pure13L101
