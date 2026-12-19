import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32470 : Forces 14 118 11 [1,3,0,0,9,0,6,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step61062 : Forces 14 118 12 [1,3,10,0,9,0,6,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step61063 : Forces 14 118 12 [1,3,10,11,9,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step105446 : Forces 14 118 13 [1,3,10,0,9,11,6,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step105447 : Forces 14 118 13 [1,3,10,12,9,11,6,0,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step176647 : Forces 14 118 16 [1,3,10,0,9,11,6,12,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176648 : Forces 14 118 16 [1,3,10,15,9,11,6,12,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step182537 : Forces 14 118 17 [1,3,10,0,9,11,6,12,15,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182538 : Forces 14 118 17 [1,3,10,16,9,11,6,12,15,8,0,5,2] [] Required := by
  refine collision 2 5 7 10 35 ?_
  decide +kernel

theorem step182539 : Forces 14 118 17 [1,3,10,0,9,11,6,12,15,8,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step176649 : Forces 14 118 16 [1,3,10,0,9,11,6,12,15,8,0,5,2] [] Required := by
  refine splitGap ?_ step182537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176650 : Forces 14 118 16 [1,3,10,0,9,11,6,12,0,8,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step166359 : Forces 14 118 15 [1,3,10,0,9,11,6,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step176647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176649⟩, True.intro⟩, step176650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145265 : Forces 14 118 14 [1,3,10,0,9,11,6,12,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166359
  decide +kernel

theorem step105448 : Forces 14 118 13 [1,3,10,0,9,11,6,12,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145265
  decide +kernel

theorem step105449 : Forces 14 118 13 [1,3,10,0,9,11,6,0,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step105450 : Forces 14 118 13 [1,3,10,0,9,11,6,0,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61064 : Forces 14 118 12 [1,3,10,0,9,11,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105448⟩, step105449⟩, True.intro⟩, step105450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105451 : Forces 14 118 13 [1,3,10,0,9,0,6,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step105452 : Forces 14 118 13 [1,3,10,12,9,0,6,11,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step176651 : Forces 14 118 16 [1,3,10,0,9,12,6,11,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176652 : Forces 14 118 16 [1,3,10,15,9,12,6,11,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step182540 : Forces 14 118 17 [1,3,10,0,9,12,6,11,15,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182541 : Forces 14 118 17 [1,3,10,16,9,12,6,11,15,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step182542 : Forces 14 118 17 [1,3,10,0,9,12,6,11,15,8,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step176653 : Forces 14 118 16 [1,3,10,0,9,12,6,11,15,8,0,5,2] [] Required := by
  refine splitGap ?_ step182540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182543 : Forces 14 118 17 [1,3,10,0,9,12,6,11,0,8,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b2d2814938949878c41852082902),(2,p 0xa94940949c68841842082102),(2,p 0x4c94a02108)] ?_
  decide +kernel

theorem step182544 : Forces 14 118 17 [1,3,10,16,9,12,6,11,0,8,15,5,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step182545 : Forces 14 118 17 [1,3,10,0,9,12,6,11,16,8,15,5,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step176654 : Forces 14 118 16 [1,3,10,0,9,12,6,11,0,8,15,5,2] [] Required := by
  refine splitGap ?_ step182543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166360 : Forces 14 118 15 [1,3,10,0,9,12,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step176651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176653⟩, True.intro⟩, step176654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145266 : Forces 14 118 14 [1,3,10,0,9,12,6,11,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166360
  decide +kernel

theorem step105453 : Forces 14 118 13 [1,3,10,0,9,12,6,11,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145266
  decide +kernel

theorem step176655 : Forces 14 118 16 [1,3,10,0,9,0,6,11,12,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176656 : Forces 14 118 16 [1,3,10,15,9,0,6,11,12,8,0,5,2] [] Required := by
  refine collision 1 5 6 10 37 ?_
  decide +kernel

theorem step182546 : Forces 14 118 17 [1,3,10,0,9,15,6,11,12,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182547 : Forces 14 118 17 [1,3,10,16,9,15,6,11,12,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step182548 : Forces 14 118 17 [1,3,10,0,9,15,6,11,12,8,16,5,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step176657 : Forces 14 118 16 [1,3,10,0,9,15,6,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step182546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176658 : Forces 14 118 16 [1,3,10,0,9,0,6,11,12,8,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step166361 : Forces 14 118 15 [1,3,10,0,9,0,6,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step176655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176656⟩, True.intro⟩, step176657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145267 : Forces 14 118 14 [1,3,10,0,9,0,6,11,12,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166361
  decide +kernel

theorem step105454 : Forces 14 118 13 [1,3,10,0,9,0,6,11,12,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145267
  decide +kernel

theorem step105455 : Forces 14 118 13 [1,3,10,0,9,0,6,11,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61065 : Forces 14 118 12 [1,3,10,0,9,0,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105452⟩, True.intro⟩, step105453⟩, True.intro⟩, True.intro⟩, step105454⟩, True.intro⟩, step105455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105456 : Forces 14 118 13 [1,3,10,0,9,0,6,0,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step105457 : Forces 14 118 13 [1,3,10,12,9,0,6,0,11,8,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step176659 : Forces 14 118 16 [1,3,10,0,9,12,6,0,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step182549 : Forces 14 118 17 [1,3,10,15,9,12,6,0,11,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step182550 : Forces 14 118 17 [1,3,10,15,9,12,6,16,11,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step182551 : Forces 14 118 17 [1,3,10,15,9,12,6,0,11,8,16,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step176660 : Forces 14 118 16 [1,3,10,15,9,12,6,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step182549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182550⟩, True.intro⟩, True.intro⟩, step182551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176661 : Forces 14 118 16 [1,3,10,0,9,12,6,15,11,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step182552 : Forces 14 118 17 [1,3,10,0,9,12,6,0,11,8,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step182553 : Forces 14 118 17 [1,3,10,16,9,12,6,0,11,8,15,5,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step182554 : Forces 14 118 17 [1,3,10,0,9,12,6,16,11,8,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step176662 : Forces 14 118 16 [1,3,10,0,9,12,6,0,11,8,15,5,2] [] Required := by
  refine splitGap ?_ step182552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166362 : Forces 14 118 15 [1,3,10,0,9,12,6,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176661⟩, True.intro⟩, True.intro⟩, step176662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145268 : Forces 14 118 14 [1,3,10,0,9,12,6,0,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166362
  decide +kernel

theorem step105458 : Forces 14 118 13 [1,3,10,0,9,12,6,0,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145268
  decide +kernel

theorem step176663 : Forces 14 118 16 [1,3,10,0,9,0,6,12,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176664 : Forces 14 118 16 [1,3,10,15,9,0,6,12,11,8,0,5,2] [] Required := by
  refine collision 1 5 6 10 37 ?_
  decide +kernel

theorem step182555 : Forces 14 118 17 [1,3,10,0,9,15,6,12,11,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182556 : Forces 14 118 17 [1,3,10,16,9,15,6,12,11,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step182557 : Forces 14 118 17 [1,3,10,0,9,15,6,12,11,8,16,5,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step176665 : Forces 14 118 16 [1,3,10,0,9,15,6,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step182555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176666 : Forces 14 118 16 [1,3,10,0,9,0,6,12,11,8,15,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step166363 : Forces 14 118 15 [1,3,10,0,9,0,6,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176664⟩, True.intro⟩, step176665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145269 : Forces 14 118 14 [1,3,10,0,9,0,6,12,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166363
  decide +kernel

theorem step105459 : Forces 14 118 13 [1,3,10,0,9,0,6,12,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145269
  decide +kernel

theorem step105460 : Forces 14 118 13 [1,3,10,0,9,0,6,0,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61066 : Forces 14 118 12 [1,3,10,0,9,0,6,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step105456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105457⟩, True.intro⟩, step105458⟩, True.intro⟩, step105459⟩, True.intro⟩, True.intro⟩, step105460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61067 : Forces 14 118 12 [1,3,10,0,9,0,6,0,0,8,11,5,2] [] Required := by
  refine priced 9999 [(294,p 0xdae520e44831468a41852082902),(882,p 0xaa6420e3c731458841842082102),(1471,p 0xaa6420e3c63142908)] ?_
  decide +kernel

theorem step32471 : Forces 14 118 11 [1,3,10,0,9,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step61062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61063⟩, True.intro⟩, step61064⟩, True.intro⟩, step61065⟩, step61066⟩, True.intro⟩, step61067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61068 : Forces 14 118 12 [1,3,0,10,9,0,6,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398834518828c2),(2,p 0x6cd5a8aaa4a0e447314318824418820c2),(2,p 0x6ad64d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step61069 : Forces 14 118 12 [1,3,11,10,9,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step105461 : Forces 14 118 13 [1,3,0,10,9,11,6,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step105462 : Forces 14 118 13 [1,3,12,10,9,11,6,0,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step145270 : Forces 14 118 14 [1,3,0,10,9,11,6,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145271 : Forces 14 118 14 [1,3,13,10,9,11,6,12,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step145272 : Forces 14 118 14 [1,3,0,10,9,11,6,12,13,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step145273 : Forces 14 118 14 [1,3,0,10,9,11,6,12,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step105463 : Forces 14 118 13 [1,3,0,10,9,11,6,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145272⟩, True.intro⟩, step145273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105464 : Forces 14 118 13 [1,3,0,10,9,11,6,0,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step105465 : Forces 14 118 13 [1,3,0,10,9,11,6,0,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61070 : Forces 14 118 12 [1,3,0,10,9,11,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105463⟩, step105464⟩, True.intro⟩, step105465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105466 : Forces 14 118 13 [1,3,0,10,9,0,6,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step105467 : Forces 14 118 13 [1,3,12,10,9,0,6,11,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step145274 : Forces 14 118 14 [1,3,0,10,9,12,6,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145275 : Forces 14 118 14 [1,3,13,10,9,12,6,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145276 : Forces 14 118 14 [1,3,0,10,9,12,6,11,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145277 : Forces 14 118 14 [1,3,0,10,9,12,6,11,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step105468 : Forces 14 118 13 [1,3,0,10,9,12,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145276⟩, True.intro⟩, step145277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105469 : Forces 14 118 13 [1,3,0,10,9,0,6,11,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105470 : Forces 14 118 13 [1,3,0,10,9,0,6,11,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61071 : Forces 14 118 12 [1,3,0,10,9,0,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105467⟩, True.intro⟩, True.intro⟩, step105468⟩, True.intro⟩, True.intro⟩, step105469⟩, True.intro⟩, step105470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61072 : Forces 14 118 12 [1,3,0,10,9,0,6,0,11,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step61073 : Forces 14 118 12 [1,3,0,10,9,0,6,0,0,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step32472 : Forces 14 118 11 [1,3,0,10,9,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step61068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61069⟩, True.intro⟩, True.intro⟩, step61070⟩, True.intro⟩, step61071⟩, step61072⟩, True.intro⟩, step61073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61074 : Forces 14 118 12 [1,3,0,0,9,10,6,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step105471 : Forces 14 118 13 [1,3,11,0,9,10,6,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step105472 : Forces 14 118 13 [1,3,11,12,9,10,6,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step145278 : Forces 14 118 14 [1,3,11,0,9,10,6,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step145279 : Forces 14 118 14 [1,3,11,13,9,10,6,12,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step145280 : Forces 14 118 14 [1,3,11,0,9,10,6,12,13,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step145281 : Forces 14 118 14 [1,3,11,0,9,10,6,12,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step105473 : Forces 14 118 13 [1,3,11,0,9,10,6,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145280⟩, True.intro⟩, step145281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145282 : Forces 14 118 14 [1,3,11,0,9,10,6,0,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step145283 : Forces 14 118 14 [1,3,11,13,9,10,6,0,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step145284 : Forces 14 118 14 [1,3,11,0,9,10,6,13,12,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step145285 : Forces 14 118 14 [1,3,11,0,9,10,6,0,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105474 : Forces 14 118 13 [1,3,11,0,9,10,6,0,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step145282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145284⟩, True.intro⟩, True.intro⟩, step145285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105475 : Forces 14 118 13 [1,3,11,0,9,10,6,0,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61075 : Forces 14 118 12 [1,3,11,0,9,10,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105473⟩, step105474⟩, True.intro⟩, step105475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105476 : Forces 14 118 13 [1,3,0,11,9,10,6,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step105477 : Forces 14 118 13 [1,3,12,11,9,10,6,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step145286 : Forces 14 118 14 [1,3,0,11,9,10,6,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145287 : Forces 14 118 14 [1,3,13,11,9,10,6,12,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step145288 : Forces 14 118 14 [1,3,0,11,9,10,6,12,13,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step145289 : Forces 14 118 14 [1,3,0,11,9,10,6,12,0,8,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step105478 : Forces 14 118 13 [1,3,0,11,9,10,6,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145288⟩, True.intro⟩, step145289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105479 : Forces 14 118 13 [1,3,0,11,9,10,6,0,12,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step105480 : Forces 14 118 13 [1,3,0,11,9,10,6,0,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61076 : Forces 14 118 12 [1,3,0,11,9,10,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105478⟩, step105479⟩, True.intro⟩, step105480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105481 : Forces 14 118 13 [1,3,0,0,9,10,6,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step105482 : Forces 14 118 13 [1,3,12,0,9,10,6,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step145290 : Forces 14 118 14 [1,3,0,12,9,10,6,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145291 : Forces 14 118 14 [1,3,13,12,9,10,6,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145292 : Forces 14 118 14 [1,3,0,12,9,10,6,11,13,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step145293 : Forces 14 118 14 [1,3,0,12,9,10,6,11,0,8,13,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step105483 : Forces 14 118 13 [1,3,0,12,9,10,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145292⟩, True.intro⟩, step145293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145294 : Forces 14 118 14 [1,3,0,0,9,10,6,11,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step145295 : Forces 14 118 14 [1,3,13,0,9,10,6,11,12,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145296 : Forces 14 118 14 [1,3,0,13,9,10,6,11,12,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step145297 : Forces 14 118 14 [1,3,0,0,9,10,6,11,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105484 : Forces 14 118 13 [1,3,0,0,9,10,6,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step145294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145295⟩, step145296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105485 : Forces 14 118 13 [1,3,0,0,9,10,6,11,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61077 : Forces 14 118 12 [1,3,0,0,9,10,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105482⟩, step105483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105484⟩, True.intro⟩, step105485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61078 : Forces 14 118 12 [1,3,0,0,9,10,6,0,11,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step61079 : Forces 14 118 12 [1,3,0,0,9,10,6,0,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32473 : Forces 14 118 11 [1,3,0,0,9,10,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step61074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61075⟩, step61076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61077⟩, step61078⟩, True.intro⟩, step61079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61080 : Forces 14 118 12 [1,3,0,0,9,0,6,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step105486 : Forces 14 118 13 [1,3,11,0,9,0,6,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step105487 : Forces 14 118 13 [1,3,11,12,9,0,6,10,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step145298 : Forces 14 118 14 [1,3,11,0,9,12,6,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step145299 : Forces 14 118 14 [1,3,11,13,9,12,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step145300 : Forces 14 118 14 [1,3,11,0,9,12,6,10,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145301 : Forces 14 118 14 [1,3,11,0,9,12,6,10,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step105488 : Forces 14 118 13 [1,3,11,0,9,12,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145300⟩, True.intro⟩, step145301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145302 : Forces 14 118 14 [1,3,11,0,9,0,6,10,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step145303 : Forces 14 118 14 [1,3,11,13,9,0,6,10,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step145304 : Forces 14 118 14 [1,3,11,0,9,13,6,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step145305 : Forces 14 118 14 [1,3,11,0,9,0,6,10,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105489 : Forces 14 118 13 [1,3,11,0,9,0,6,10,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step145302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145303⟩, True.intro⟩, step145304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105490 : Forces 14 118 13 [1,3,11,0,9,0,6,10,0,8,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step61081 : Forces 14 118 12 [1,3,11,0,9,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105487⟩, True.intro⟩, step105488⟩, True.intro⟩, True.intro⟩, step105489⟩, True.intro⟩, step105490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105491 : Forces 14 118 13 [1,3,0,11,9,0,6,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step105492 : Forces 14 118 13 [1,3,12,11,9,0,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145306 : Forces 14 118 14 [1,3,0,11,9,12,6,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145307 : Forces 14 118 14 [1,3,13,11,9,12,6,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145308 : Forces 14 118 14 [1,3,0,11,9,12,6,10,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145309 : Forces 14 118 14 [1,3,0,11,9,12,6,10,0,8,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step105493 : Forces 14 118 13 [1,3,0,11,9,12,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145308⟩, True.intro⟩, step145309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105494 : Forces 14 118 13 [1,3,0,11,9,0,6,10,12,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step105495 : Forces 14 118 13 [1,3,0,11,9,0,6,10,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step61082 : Forces 14 118 12 [1,3,0,11,9,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105492⟩, True.intro⟩, True.intro⟩, step105493⟩, True.intro⟩, True.intro⟩, step105494⟩, True.intro⟩, step105495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105496 : Forces 14 118 13 [1,3,0,0,9,11,6,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step105497 : Forces 14 118 13 [1,3,12,0,9,11,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145310 : Forces 14 118 14 [1,3,0,12,9,11,6,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145311 : Forces 14 118 14 [1,3,13,12,9,11,6,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145312 : Forces 14 118 14 [1,3,0,12,9,11,6,10,13,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step145313 : Forces 14 118 14 [1,3,0,12,9,11,6,10,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step105498 : Forces 14 118 13 [1,3,0,12,9,11,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145312⟩, True.intro⟩, step145313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105499 : Forces 14 118 13 [1,3,0,0,9,11,6,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step105500 : Forces 14 118 13 [1,3,0,0,9,11,6,10,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61083 : Forces 14 118 12 [1,3,0,0,9,11,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105497⟩, step105498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105499⟩, True.intro⟩, step105500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105501 : Forces 14 118 13 [1,3,0,0,9,0,6,10,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step105502 : Forces 14 118 13 [1,3,12,0,9,0,6,10,11,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step105503 : Forces 14 118 13 [1,3,0,12,9,0,6,10,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step105504 : Forces 14 118 13 [1,3,0,0,9,12,6,10,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step105505 : Forces 14 118 13 [1,3,0,0,9,0,6,10,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61084 : Forces 14 118 12 [1,3,0,0,9,0,6,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step105501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105502⟩, step105503⟩, True.intro⟩, step105504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61085 : Forces 14 118 12 [1,3,0,0,9,0,6,10,0,8,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32474 : Forces 14 118 11 [1,3,0,0,9,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step61080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61081⟩, step61082⟩, True.intro⟩, step61083⟩, True.intro⟩, True.intro⟩, step61084⟩, True.intro⟩, step61085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61086 : Forces 14 118 12 [1,3,0,0,9,0,6,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step105506 : Forces 14 118 13 [1,3,11,0,9,0,6,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step105507 : Forces 14 118 13 [1,3,11,12,9,0,6,0,10,8,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step105508 : Forces 14 118 13 [1,3,11,0,9,12,6,0,10,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step105509 : Forces 14 118 13 [1,3,11,0,9,0,6,12,10,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step105510 : Forces 14 118 13 [1,3,11,0,9,0,6,0,10,8,12,5,2] [] Required := by
  refine priced 20 [(1,p 0x2a520e44731468a41852082902),(1,p 0x2a520e44731458a41852082902),(3,p 0x22420e3c63142108)] ?_
  decide +kernel

theorem step61087 : Forces 14 118 12 [1,3,11,0,9,0,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step105506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105507⟩, True.intro⟩, step105508⟩, True.intro⟩, step105509⟩, True.intro⟩, True.intro⟩, step105510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61088 : Forces 14 118 12 [1,3,0,11,9,0,6,0,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step105511 : Forces 14 118 13 [1,3,0,0,9,11,6,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step145314 : Forces 14 118 14 [1,3,12,0,9,11,6,0,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step145315 : Forces 14 118 14 [1,3,12,13,9,11,6,0,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step166364 : Forces 14 118 15 [1,3,12,0,9,11,6,13,10,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step166365 : Forces 14 118 15 [1,3,12,14,9,11,6,13,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step166366 : Forces 14 118 15 [1,3,12,0,9,11,6,13,10,8,14,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step145316 : Forces 14 118 14 [1,3,12,0,9,11,6,13,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step166364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145317 : Forces 14 118 14 [1,3,12,0,9,11,6,0,10,8,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step105512 : Forces 14 118 13 [1,3,12,0,9,11,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step145314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145316⟩, True.intro⟩, True.intro⟩, step145317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105513 : Forces 14 118 13 [1,3,0,12,9,11,6,0,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105514 : Forces 14 118 13 [1,3,0,0,9,11,6,12,10,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step105515 : Forces 14 118 13 [1,3,0,0,9,11,6,0,10,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61089 : Forces 14 118 12 [1,3,0,0,9,11,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step105511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105512⟩, step105513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105514⟩, True.intro⟩, True.intro⟩, step105515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105516 : Forces 14 118 13 [1,3,0,0,9,0,6,11,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step145318 : Forces 14 118 14 [1,3,12,0,9,0,6,11,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step145319 : Forces 14 118 14 [1,3,12,13,9,0,6,11,10,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step166367 : Forces 14 118 15 [1,3,12,0,9,13,6,11,10,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step166368 : Forces 14 118 15 [1,3,12,14,9,13,6,11,10,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step166369 : Forces 14 118 15 [1,3,12,0,9,13,6,11,10,8,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step145320 : Forces 14 118 14 [1,3,12,0,9,13,6,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step166367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145321 : Forces 14 118 14 [1,3,12,0,9,0,6,11,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step105517 : Forces 14 118 13 [1,3,12,0,9,0,6,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step145318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145319⟩, True.intro⟩, step145320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105518 : Forces 14 118 13 [1,3,0,12,9,0,6,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step105519 : Forces 14 118 13 [1,3,0,0,9,12,6,11,10,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step105520 : Forces 14 118 13 [1,3,0,0,9,0,6,11,10,8,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61090 : Forces 14 118 12 [1,3,0,0,9,0,6,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step105516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105517⟩, step105518⟩, True.intro⟩, step105519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61091 : Forces 14 118 12 [1,3,0,0,9,0,6,0,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32475 : Forces 14 118 11 [1,3,0,0,9,0,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step61086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61087⟩, step61088⟩, True.intro⟩, step61089⟩, True.intro⟩, step61090⟩, True.intro⟩, True.intro⟩, step61091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61092 : Forces 14 118 12 [1,3,0,0,9,0,6,0,0,8,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b5ca41c990628f34518828c2),(2,p 0x1554941c88e628d24418820c2),(2,p 0x134c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step61093 : Forces 14 118 12 [1,3,11,0,9,0,6,0,0,8,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step105521 : Forces 14 118 13 [1,3,0,11,9,0,6,0,0,8,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdae520e4c8314398834518828c2),(2,p 0xaaa4a0e447314318824418820c2),(2,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105522 : Forces 14 118 13 [1,3,12,11,9,0,6,0,0,8,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step105523 : Forces 14 118 13 [1,3,0,11,9,12,6,0,0,8,10,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step105524 : Forces 14 118 13 [1,3,0,11,9,0,6,12,0,8,10,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step105525 : Forces 14 118 13 [1,3,0,11,9,0,6,0,12,8,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step61094 : Forces 14 118 12 [1,3,0,11,9,0,6,0,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step105521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105522⟩, True.intro⟩, True.intro⟩, step105523⟩, True.intro⟩, step105524⟩, step105525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61095 : Forces 14 118 12 [1,3,0,0,9,11,6,0,0,8,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step61096 : Forces 14 118 12 [1,3,0,0,9,0,6,11,0,8,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step61097 : Forces 14 118 12 [1,3,0,0,9,0,6,0,11,8,10,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step32476 : Forces 14 118 11 [1,3,0,0,9,0,6,0,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step61092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61093⟩, step61094⟩, True.intro⟩, step61095⟩, True.intro⟩, step61096⟩, step61097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17467 : Forces 14 118 10 [1,3,0,0,9,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32471⟩, step32472⟩, True.intro⟩, step32473⟩, True.intro⟩, step32474⟩, step32475⟩, True.intro⟩, step32476⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
