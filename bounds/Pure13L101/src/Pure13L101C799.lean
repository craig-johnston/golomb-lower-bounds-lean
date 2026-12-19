import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31863 : Forces 13 101 9 [1,3,0,5,7,0,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step31864 : Forces 13 101 9 [1,3,8,5,7,0,0,0,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step67614 : Forces 13 101 10 [1,3,0,5,7,8,0,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step67615 : Forces 13 101 10 [1,3,9,5,7,8,0,0,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step123626 : Forces 13 101 11 [1,3,0,5,7,8,9,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step123627 : Forces 13 101 11 [1,3,10,5,7,8,9,0,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step123628 : Forces 13 101 11 [1,3,0,5,7,8,9,10,0,6,0,2] [] Required := by
  refine priced 9996 [(345,p 0x64c5a8c98940a49c4a4c34518828c2),(345,p 0x64c5a8c94940a49c4a4c34518828c2),(344,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step197355 : Forces 13 101 12 [1,3,0,5,7,8,9,0,10,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step197356 : Forces 13 101 12 [1,3,11,5,7,8,9,0,10,6,0,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step197357 : Forces 13 101 12 [1,3,0,5,7,8,9,11,10,6,0,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step197358 : Forces 13 101 12 [1,3,0,5,7,8,9,0,10,6,11,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step123629 : Forces 13 101 11 [1,3,0,5,7,8,9,0,10,6,0,2] [] Required := by
  refine splitGap ?_ step197355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197357⟩, True.intro⟩, True.intro⟩, step197358⟩, True.intro⟩
  decide +kernel

theorem step123630 : Forces 13 101 11 [1,3,0,5,7,8,9,0,0,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67616 : Forces 13 101 10 [1,3,0,5,7,8,9,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step123626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123628⟩, step123629⟩, True.intro⟩, step123630⟩, True.intro⟩
  decide +kernel

theorem step123631 : Forces 13 101 11 [1,3,0,5,7,8,0,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123632 : Forces 13 101 11 [1,3,10,5,7,8,0,9,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step123633 : Forces 13 101 11 [1,3,0,5,7,8,10,9,0,6,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step123634 : Forces 13 101 11 [1,3,0,5,7,8,0,9,10,6,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step123635 : Forces 13 101 11 [1,3,0,5,7,8,0,9,0,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67617 : Forces 13 101 10 [1,3,0,5,7,8,0,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step123631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123633⟩, True.intro⟩, step123634⟩, True.intro⟩, step123635⟩, True.intro⟩
  decide +kernel

theorem step67618 : Forces 13 101 10 [1,3,0,5,7,8,0,0,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step67619 : Forces 13 101 10 [1,3,0,5,7,8,0,0,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step31865 : Forces 13 101 9 [1,3,0,5,7,8,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step67614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67616⟩, step67617⟩, step67618⟩, True.intro⟩, step67619⟩, True.intro⟩
  decide +kernel

theorem step67620 : Forces 13 101 10 [1,3,0,5,7,0,8,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67621 : Forces 13 101 10 [1,3,9,5,7,0,8,0,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step123636 : Forces 13 101 11 [1,3,0,5,7,9,8,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step123637 : Forces 13 101 11 [1,3,10,5,7,9,8,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step123638 : Forces 13 101 11 [1,3,0,5,7,9,8,10,0,6,0,2] [] Required := by
  refine priced 9996 [(345,p 0x64c5a8c98940a49c4a4c34518828c2),(345,p 0x64c5a8c94940a49c4a4c34518828c2),(344,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step123639 : Forces 13 101 11 [1,3,0,5,7,9,8,0,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step123640 : Forces 13 101 11 [1,3,0,5,7,9,8,0,0,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67622 : Forces 13 101 10 [1,3,0,5,7,9,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step123636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123638⟩, step123639⟩, True.intro⟩, step123640⟩, True.intro⟩
  decide +kernel

theorem step123641 : Forces 13 101 11 [1,3,0,5,7,0,8,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123642 : Forces 13 101 11 [1,3,10,5,7,0,8,9,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step123643 : Forces 13 101 11 [1,3,0,5,7,10,8,9,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step123644 : Forces 13 101 11 [1,3,0,5,7,0,8,9,10,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step123645 : Forces 13 101 11 [1,3,0,5,7,0,8,9,0,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67623 : Forces 13 101 10 [1,3,0,5,7,0,8,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step123641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123642⟩, True.intro⟩, True.intro⟩, step123643⟩, True.intro⟩, True.intro⟩, step123644⟩, True.intro⟩, step123645⟩, True.intro⟩
  decide +kernel

theorem step123646 : Forces 13 101 11 [1,3,0,5,7,0,8,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123647 : Forces 13 101 11 [1,3,10,5,7,0,8,0,9,6,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step197359 : Forces 13 101 12 [1,3,0,5,7,10,8,0,9,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step197360 : Forces 13 101 12 [1,3,11,5,7,10,8,0,9,6,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step197361 : Forces 13 101 12 [1,3,0,5,7,10,8,11,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step197362 : Forces 13 101 12 [1,3,0,5,7,10,8,0,9,6,11,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step123648 : Forces 13 101 11 [1,3,0,5,7,10,8,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step197359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197361⟩, True.intro⟩, True.intro⟩, step197362⟩, True.intro⟩
  decide +kernel

theorem step123649 : Forces 13 101 11 [1,3,0,5,7,0,8,10,9,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step123650 : Forces 13 101 11 [1,3,0,5,7,0,8,0,9,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67624 : Forces 13 101 10 [1,3,0,5,7,0,8,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step123646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123647⟩, True.intro⟩, True.intro⟩, step123648⟩, True.intro⟩, step123649⟩, True.intro⟩, True.intro⟩, step123650⟩, True.intro⟩
  decide +kernel

theorem step123651 : Forces 13 101 11 [1,3,0,5,7,0,8,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123652 : Forces 13 101 11 [1,3,10,5,7,0,8,0,0,6,9,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123653 : Forces 13 101 11 [1,3,0,5,7,10,8,0,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step367114 : Forces 13 101 14 [1,3,0,5,7,0,8,10,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367115 : Forces 13 101 14 [1,3,13,5,7,0,8,10,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413169 : Forces 13 101 15 [1,3,0,5,7,13,8,10,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413170 : Forces 13 101 15 [1,3,14,5,7,13,8,10,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413171 : Forces 13 101 15 [1,3,0,5,7,13,8,10,14,6,9,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step367116 : Forces 13 101 14 [1,3,0,5,7,13,8,10,0,6,9,2] [] Required := by
  refine splitGap ?_ step413169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413172 : Forces 13 101 15 [1,3,0,5,7,0,8,10,13,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413173 : Forces 13 101 15 [1,3,14,5,7,0,8,10,13,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413174 : Forces 13 101 15 [1,3,0,5,7,14,8,10,13,6,9,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step367117 : Forces 13 101 14 [1,3,0,5,7,0,8,10,13,6,9,2] [] Required := by
  refine splitGap ?_ step413172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413173⟩, True.intro⟩, True.intro⟩, step413174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286826 : Forces 13 101 13 [1,3,0,5,7,0,8,10,0,6,9,2] [] Required := by
  refine splitGap ?_ step367114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367115⟩, True.intro⟩, True.intro⟩, step367116⟩, True.intro⟩, True.intro⟩, step367117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197363 : Forces 13 101 12 [1,3,0,5,7,0,8,10,0,6,9,2] [] Required := by
  refine advance 3 5 ?_ step286826
  decide +kernel

theorem step123654 : Forces 13 101 11 [1,3,0,5,7,0,8,10,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step197363
  decide +kernel

theorem step367118 : Forces 13 101 14 [1,3,0,5,7,0,8,0,10,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367119 : Forces 13 101 14 [1,3,13,5,7,0,8,0,10,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367120 : Forces 13 101 14 [1,3,0,5,7,13,8,0,10,6,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step413175 : Forces 13 101 15 [1,3,0,5,7,0,8,13,10,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413176 : Forces 13 101 15 [1,3,14,5,7,0,8,13,10,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413177 : Forces 13 101 15 [1,3,0,5,7,14,8,13,10,6,9,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step367121 : Forces 13 101 14 [1,3,0,5,7,0,8,13,10,6,9,2] [] Required := by
  refine splitGap ?_ step413175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413176⟩, True.intro⟩, True.intro⟩, step413177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286827 : Forces 13 101 13 [1,3,0,5,7,0,8,0,10,6,9,2] [] Required := by
  refine splitGap ?_ step367118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367119⟩, True.intro⟩, True.intro⟩, step367120⟩, True.intro⟩, step367121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197364 : Forces 13 101 12 [1,3,0,5,7,0,8,0,10,6,9,2] [] Required := by
  refine advance 3 5 ?_ step286827
  decide +kernel

theorem step123655 : Forces 13 101 11 [1,3,0,5,7,0,8,0,10,6,9,2] [] Required := by
  refine advance 10 12 ?_ step197364
  decide +kernel

theorem step67625 : Forces 13 101 10 [1,3,0,5,7,0,8,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step123651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123652⟩, True.intro⟩, True.intro⟩, step123653⟩, True.intro⟩, step123654⟩, step123655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31866 : Forces 13 101 9 [1,3,0,5,7,0,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step67620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67621⟩, True.intro⟩, True.intro⟩, step67622⟩, True.intro⟩, step67623⟩, step67624⟩, True.intro⟩, step67625⟩, True.intro⟩
  decide +kernel

theorem step67626 : Forces 13 101 10 [1,3,0,5,7,0,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67627 : Forces 13 101 10 [1,3,9,5,7,0,0,8,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step123656 : Forces 13 101 11 [1,3,0,5,7,9,0,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123657 : Forces 13 101 11 [1,3,10,5,7,9,0,8,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step123658 : Forces 13 101 11 [1,3,0,5,7,9,10,8,0,6,0,2] [] Required := by
  refine priced 33 [(2,p 0x64c5a8c98940a49c4a4c34618830c2),(1,p 0x64c5a8c98940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step123659 : Forces 13 101 11 [1,3,0,5,7,9,0,8,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step123660 : Forces 13 101 11 [1,3,0,5,7,9,0,8,0,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67628 : Forces 13 101 10 [1,3,0,5,7,9,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step123656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123658⟩, True.intro⟩, step123659⟩, True.intro⟩, step123660⟩, True.intro⟩
  decide +kernel

theorem step123661 : Forces 13 101 11 [1,3,0,5,7,0,9,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123662 : Forces 13 101 11 [1,3,10,5,7,0,9,8,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step123663 : Forces 13 101 11 [1,3,0,5,7,10,9,8,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step123664 : Forces 13 101 11 [1,3,0,5,7,0,9,8,10,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step123665 : Forces 13 101 11 [1,3,0,5,7,0,9,8,0,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67629 : Forces 13 101 10 [1,3,0,5,7,0,9,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step123661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123662⟩, True.intro⟩, True.intro⟩, step123663⟩, True.intro⟩, True.intro⟩, step123664⟩, True.intro⟩, step123665⟩, True.intro⟩
  decide +kernel

theorem step67630 : Forces 13 101 10 [1,3,0,5,7,0,0,8,9,6,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step123666 : Forces 13 101 11 [1,3,0,5,7,0,0,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step123667 : Forces 13 101 11 [1,3,10,5,7,0,0,8,0,6,9,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123668 : Forces 13 101 11 [1,3,0,5,7,10,0,8,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step367122 : Forces 13 101 14 [1,3,0,5,7,0,10,8,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367123 : Forces 13 101 14 [1,3,13,5,7,0,10,8,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413178 : Forces 13 101 15 [1,3,0,5,7,13,10,8,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413179 : Forces 13 101 15 [1,3,14,5,7,13,10,8,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413180 : Forces 13 101 15 [1,3,0,5,7,13,10,8,14,6,9,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step367124 : Forces 13 101 14 [1,3,0,5,7,13,10,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step413178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367125 : Forces 13 101 14 [1,3,0,5,7,0,10,8,13,6,9,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step286828 : Forces 13 101 13 [1,3,0,5,7,0,10,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step367122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367123⟩, True.intro⟩, True.intro⟩, step367124⟩, True.intro⟩, True.intro⟩, step367125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197365 : Forces 13 101 12 [1,3,0,5,7,0,10,8,0,6,9,2] [] Required := by
  refine advance 3 5 ?_ step286828
  decide +kernel

theorem step123669 : Forces 13 101 11 [1,3,0,5,7,0,10,8,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step197365
  decide +kernel

theorem step123670 : Forces 13 101 11 [1,3,0,5,7,0,0,8,10,6,9,2] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step67631 : Forces 13 101 10 [1,3,0,5,7,0,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step123666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123667⟩, True.intro⟩, True.intro⟩, step123668⟩, step123669⟩, True.intro⟩, step123670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31867 : Forces 13 101 9 [1,3,0,5,7,0,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step67626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67627⟩, True.intro⟩, True.intro⟩, step67628⟩, step67629⟩, True.intro⟩, step67630⟩, True.intro⟩, step67631⟩, True.intro⟩
  decide +kernel

theorem step67632 : Forces 13 101 10 [1,3,0,5,7,0,0,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step67633 : Forces 13 101 10 [1,3,9,5,7,0,0,0,8,6,0,2] [] Required := by
  refine collision 2 4 8 10 14 ?_
  decide +kernel

theorem step123671 : Forces 13 101 11 [1,3,0,5,7,9,0,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step123672 : Forces 13 101 11 [1,3,10,5,7,9,0,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step197366 : Forces 13 101 12 [1,3,0,5,7,9,10,0,8,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step197367 : Forces 13 101 12 [1,3,11,5,7,9,10,0,8,6,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step197368 : Forces 13 101 12 [1,3,0,5,7,9,10,11,8,6,0,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step197369 : Forces 13 101 12 [1,3,0,5,7,9,10,0,8,6,11,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step123673 : Forces 13 101 11 [1,3,0,5,7,9,10,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step197366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197368⟩, True.intro⟩, True.intro⟩, step197369⟩, True.intro⟩
  decide +kernel

theorem step123674 : Forces 13 101 11 [1,3,0,5,7,9,0,10,8,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x19316a18b48c5a0a92730739439c82c518828c2)] ?_
  decide +kernel

theorem step123675 : Forces 13 101 11 [1,3,0,5,7,9,0,0,8,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67634 : Forces 13 101 10 [1,3,0,5,7,9,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step123671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123673⟩, step123674⟩, True.intro⟩, True.intro⟩, step123675⟩, True.intro⟩
  decide +kernel

theorem step123676 : Forces 13 101 11 [1,3,0,5,7,0,9,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123677 : Forces 13 101 11 [1,3,10,5,7,0,9,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step197370 : Forces 13 101 12 [1,3,0,5,7,10,9,0,8,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step197371 : Forces 13 101 12 [1,3,11,5,7,10,9,0,8,6,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step197372 : Forces 13 101 12 [1,3,0,5,7,10,9,11,8,6,0,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step197373 : Forces 13 101 12 [1,3,0,5,7,10,9,0,8,6,11,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step123678 : Forces 13 101 11 [1,3,0,5,7,10,9,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step197370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197372⟩, True.intro⟩, True.intro⟩, step197373⟩, True.intro⟩
  decide +kernel

theorem step123679 : Forces 13 101 11 [1,3,0,5,7,0,9,10,8,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step123680 : Forces 13 101 11 [1,3,0,5,7,0,9,0,8,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67635 : Forces 13 101 10 [1,3,0,5,7,0,9,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step123676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123677⟩, True.intro⟩, True.intro⟩, step123678⟩, True.intro⟩, step123679⟩, True.intro⟩, True.intro⟩, step123680⟩, True.intro⟩
  decide +kernel

theorem step67636 : Forces 13 101 10 [1,3,0,5,7,0,0,9,8,6,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step67637 : Forces 13 101 10 [1,3,0,5,7,0,0,0,8,6,9,2] [] Required := by
  refine priced 9 [(1,p 0x65344731439882c518828c2),(1,p 0x89e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step31868 : Forces 13 101 9 [1,3,0,5,7,0,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step67632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67633⟩, True.intro⟩, True.intro⟩, step67634⟩, step67635⟩, step67636⟩, True.intro⟩, True.intro⟩, step67637⟩, True.intro⟩
  decide +kernel

theorem step67638 : Forces 13 101 10 [1,3,0,5,7,0,0,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step67639 : Forces 13 101 10 [1,3,9,5,7,0,0,0,0,6,8,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step67640 : Forces 13 101 10 [1,3,0,5,7,9,0,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step197374 : Forces 13 101 12 [1,3,0,5,7,0,9,0,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197375 : Forces 13 101 12 [1,3,11,5,7,0,9,0,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step367126 : Forces 13 101 14 [1,3,0,5,7,11,9,0,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step367127 : Forces 13 101 14 [1,3,13,5,7,11,9,0,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step436156 : Forces 13 101 16 [1,3,0,5,7,11,9,13,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436157 : Forces 13 101 16 [1,3,15,5,7,11,9,13,0,6,8,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step449607 : Forces 13 101 18 [1,3,0,5,7,11,9,13,15,6,8,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449608 : Forces 13 101 18 [1,3,17,5,7,11,9,13,15,6,8,2] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step445842 : Forces 13 101 17 [1,3,0,5,7,11,9,13,15,6,8,2] [] Required := by
  refine splitGap ?_ step449607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436158 : Forces 13 101 16 [1,3,0,5,7,11,9,13,15,6,8,2] [] Required := by
  refine advance 9 12 ?_ step445842
  decide +kernel

theorem step413181 : Forces 13 101 15 [1,3,0,5,7,11,9,13,0,6,8,2] [] Required := by
  refine splitGap ?_ step436156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367128 : Forces 13 101 14 [1,3,0,5,7,11,9,13,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step413181
  decide +kernel

theorem step367129 : Forces 13 101 14 [1,3,0,5,7,11,9,0,13,6,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step286829 : Forces 13 101 13 [1,3,0,5,7,11,9,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step367126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367128⟩, step367129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197376 : Forces 13 101 12 [1,3,0,5,7,11,9,0,0,6,8,2] [] Required := by
  refine advance 3 5 ?_ step286829
  decide +kernel

theorem step367130 : Forces 13 101 14 [1,3,0,5,7,0,9,11,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367131 : Forces 13 101 14 [1,3,13,5,7,0,9,11,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step367132 : Forces 13 101 14 [1,3,0,5,7,13,9,11,0,6,8,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step436159 : Forces 13 101 16 [1,3,0,5,7,0,9,11,13,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step436160 : Forces 13 101 16 [1,3,15,5,7,0,9,11,13,6,8,2] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step436161 : Forces 13 101 16 [1,3,0,5,7,15,9,11,13,6,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step413182 : Forces 13 101 15 [1,3,0,5,7,0,9,11,13,6,8,2] [] Required := by
  refine splitGap ?_ step436159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436160⟩, True.intro⟩, True.intro⟩, step436161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367133 : Forces 13 101 14 [1,3,0,5,7,0,9,11,13,6,8,2] [] Required := by
  refine advance 9 11 ?_ step413182
  decide +kernel

theorem step286830 : Forces 13 101 13 [1,3,0,5,7,0,9,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step367130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367131⟩, True.intro⟩, True.intro⟩, step367132⟩, True.intro⟩, True.intro⟩, step367133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197377 : Forces 13 101 12 [1,3,0,5,7,0,9,11,0,6,8,2] [] Required := by
  refine advance 3 5 ?_ step286830
  decide +kernel

theorem step367134 : Forces 13 101 14 [1,3,0,5,7,0,9,0,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367135 : Forces 13 101 14 [1,3,13,5,7,0,9,0,11,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step367136 : Forces 13 101 14 [1,3,0,5,7,13,9,0,11,6,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step367137 : Forces 13 101 14 [1,3,0,5,7,0,9,13,11,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step286831 : Forces 13 101 13 [1,3,0,5,7,0,9,0,11,6,8,2] [] Required := by
  refine splitGap ?_ step367134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367135⟩, True.intro⟩, True.intro⟩, step367136⟩, True.intro⟩, step367137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197378 : Forces 13 101 12 [1,3,0,5,7,0,9,0,11,6,8,2] [] Required := by
  refine advance 3 5 ?_ step286831
  decide +kernel

theorem step123681 : Forces 13 101 11 [1,3,0,5,7,0,9,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step197374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197375⟩, True.intro⟩, True.intro⟩, step197376⟩, True.intro⟩, step197377⟩, step197378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67641 : Forces 13 101 10 [1,3,0,5,7,0,9,0,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step123681
  decide +kernel

theorem step197379 : Forces 13 101 12 [1,3,0,5,7,0,0,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step197380 : Forces 13 101 12 [1,3,11,5,7,0,0,9,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step367138 : Forces 13 101 14 [1,3,0,5,7,11,0,9,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step367139 : Forces 13 101 14 [1,3,13,5,7,11,0,9,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step436162 : Forces 13 101 16 [1,3,0,5,7,11,13,9,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436163 : Forces 13 101 16 [1,3,15,5,7,11,13,9,0,6,8,2] [] Required := by
  refine collision 0 4 5 7 24 ?_
  decide +kernel

theorem step436164 : Forces 13 101 16 [1,3,0,5,7,11,13,9,15,6,8,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step413183 : Forces 13 101 15 [1,3,0,5,7,11,13,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step436162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367140 : Forces 13 101 14 [1,3,0,5,7,11,13,9,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step413183
  decide +kernel

theorem step436165 : Forces 13 101 16 [1,3,0,5,7,11,0,9,13,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436166 : Forces 13 101 16 [1,3,15,5,7,11,0,9,13,6,8,2] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step436167 : Forces 13 101 16 [1,3,0,5,7,11,15,9,13,6,8,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step413184 : Forces 13 101 15 [1,3,0,5,7,11,0,9,13,6,8,2] [] Required := by
  refine splitGap ?_ step436165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367141 : Forces 13 101 14 [1,3,0,5,7,11,0,9,13,6,8,2] [] Required := by
  refine advance 9 11 ?_ step413184
  decide +kernel

theorem step286832 : Forces 13 101 13 [1,3,0,5,7,11,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step367138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367140⟩, True.intro⟩, step367141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197381 : Forces 13 101 12 [1,3,0,5,7,11,0,9,0,6,8,2] [] Required := by
  refine advance 3 5 ?_ step286832
  decide +kernel

theorem step367142 : Forces 13 101 14 [1,3,0,5,7,0,11,9,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367143 : Forces 13 101 14 [1,3,13,5,7,0,11,9,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step367144 : Forces 13 101 14 [1,3,0,5,7,13,11,9,0,6,8,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step367145 : Forces 13 101 14 [1,3,0,5,7,0,11,9,13,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step286833 : Forces 13 101 13 [1,3,0,5,7,0,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step367142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367143⟩, True.intro⟩, True.intro⟩, step367144⟩, True.intro⟩, True.intro⟩, step367145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197382 : Forces 13 101 12 [1,3,0,5,7,0,11,9,0,6,8,2] [] Required := by
  refine advance 3 5 ?_ step286833
  decide +kernel

theorem step197383 : Forces 13 101 12 [1,3,0,5,7,0,0,9,11,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step123682 : Forces 13 101 11 [1,3,0,5,7,0,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step197379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197380⟩, True.intro⟩, True.intro⟩, step197381⟩, step197382⟩, True.intro⟩, step197383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67642 : Forces 13 101 10 [1,3,0,5,7,0,0,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step123682
  decide +kernel

theorem step67643 : Forces 13 101 10 [1,3,0,5,7,0,0,0,9,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x65344731439882c518828c2),(1,p 0x89e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step31869 : Forces 13 101 9 [1,3,0,5,7,0,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step67638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67639⟩, True.intro⟩, True.intro⟩, step67640⟩, step67641⟩, step67642⟩, step67643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14373 : Forces 13 101 8 [1,3,0,5,7,0,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step31863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31864⟩, True.intro⟩, True.intro⟩, step31865⟩, step31866⟩, step31867⟩, step31868⟩, True.intro⟩, step31869⟩, True.intro⟩
  decide +kernel

end Pure13L101
