import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44115 : Forces 13 101 9 [2,1,0,0,0,6,0,0,7,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44116 : Forces 13 101 9 [2,1,8,0,0,6,0,0,7,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step154464 : Forces 13 101 11 [2,1,0,8,0,6,0,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154465 : Forces 13 101 11 [2,1,10,8,0,6,0,0,7,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step236017 : Forces 13 101 12 [2,1,0,8,10,6,0,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step236018 : Forces 13 101 12 [2,1,11,8,10,6,0,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step331616 : Forces 13 101 13 [2,1,0,8,10,6,11,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331617 : Forces 13 101 13 [2,1,12,8,10,6,11,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step395506 : Forces 13 101 14 [2,1,0,8,10,6,11,12,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395507 : Forces 13 101 14 [2,1,13,8,10,6,11,12,7,0,4,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step395508 : Forces 13 101 14 [2,1,0,8,10,6,11,12,7,13,4,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step331618 : Forces 13 101 13 [2,1,0,8,10,6,11,12,7,0,4,5] [] Required := by
  refine splitGap ?_ step395506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331619 : Forces 13 101 13 [2,1,0,8,10,6,11,0,7,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step236019 : Forces 13 101 12 [2,1,0,8,10,6,11,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331618⟩, True.intro⟩, step331619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236020 : Forces 13 101 12 [2,1,0,8,10,6,0,11,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step236021 : Forces 13 101 12 [2,1,0,8,10,6,0,0,7,11,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step154466 : Forces 13 101 11 [2,1,0,8,10,6,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step236017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236019⟩, step236020⟩, True.intro⟩, step236021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236022 : Forces 13 101 12 [2,1,0,8,0,6,10,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236023 : Forces 13 101 12 [2,1,11,8,0,6,10,0,7,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step331620 : Forces 13 101 13 [2,1,0,8,11,6,10,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331621 : Forces 13 101 13 [2,1,12,8,11,6,10,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step331622 : Forces 13 101 13 [2,1,0,8,11,6,10,12,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step331623 : Forces 13 101 13 [2,1,0,8,11,6,10,0,7,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236024 : Forces 13 101 12 [2,1,0,8,11,6,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331622⟩, True.intro⟩, step331623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331624 : Forces 13 101 13 [2,1,0,8,0,6,10,11,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331625 : Forces 13 101 13 [2,1,12,8,0,6,10,11,7,0,4,5] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step331626 : Forces 13 101 13 [2,1,0,8,12,6,10,11,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step331627 : Forces 13 101 13 [2,1,0,8,0,6,10,11,7,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step236025 : Forces 13 101 12 [2,1,0,8,0,6,10,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step331624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331625⟩, True.intro⟩, step331626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236026 : Forces 13 101 12 [2,1,0,8,0,6,10,0,7,11,4,5] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step154467 : Forces 13 101 11 [2,1,0,8,0,6,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step236022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236023⟩, True.intro⟩, step236024⟩, True.intro⟩, True.intro⟩, step236025⟩, True.intro⟩, step236026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236027 : Forces 13 101 12 [2,1,0,8,0,6,0,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236028 : Forces 13 101 12 [2,1,11,8,0,6,0,10,7,0,4,5] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step236029 : Forces 13 101 12 [2,1,0,8,11,6,0,10,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step236030 : Forces 13 101 12 [2,1,0,8,0,6,11,10,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step236031 : Forces 13 101 12 [2,1,0,8,0,6,0,10,7,11,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154468 : Forces 13 101 11 [2,1,0,8,0,6,0,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step236027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236028⟩, True.intro⟩, step236029⟩, True.intro⟩, step236030⟩, True.intro⟩, True.intro⟩, step236031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154469 : Forces 13 101 11 [2,1,0,8,0,6,0,0,7,10,4,5] [] Required := by
  refine priced 10002 [(1250,p 0x5d320e61e394824418820c2),(417,p 0x4d11ce61a314824418820c2)] ?_
  decide +kernel

theorem step91196 : Forces 13 101 10 [2,1,0,8,0,6,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step154464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154465⟩, True.intro⟩, step154466⟩, True.intro⟩, step154467⟩, step154468⟩, True.intro⟩, step154469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44117 : Forces 13 101 9 [2,1,0,8,0,6,0,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91196
  decide +kernel

theorem step154470 : Forces 13 101 11 [2,1,0,0,8,6,0,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step154471 : Forces 13 101 11 [2,1,10,0,8,6,0,0,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step236032 : Forces 13 101 12 [2,1,0,10,8,6,0,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step236033 : Forces 13 101 12 [2,1,11,10,8,6,0,0,7,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step331628 : Forces 13 101 13 [2,1,0,10,8,6,11,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331629 : Forces 13 101 13 [2,1,12,10,8,6,11,0,7,0,4,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step331630 : Forces 13 101 13 [2,1,0,10,8,6,11,12,7,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step395509 : Forces 13 101 14 [2,1,0,10,8,6,11,0,7,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step395510 : Forces 13 101 14 [2,1,13,10,8,6,11,0,7,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step395511 : Forces 13 101 14 [2,1,0,10,8,6,11,13,7,12,4,5] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step331631 : Forces 13 101 13 [2,1,0,10,8,6,11,0,7,12,4,5] [] Required := by
  refine splitGap ?_ step395509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236034 : Forces 13 101 12 [2,1,0,10,8,6,11,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331630⟩, True.intro⟩, step331631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236035 : Forces 13 101 12 [2,1,0,10,8,6,0,11,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step236036 : Forces 13 101 12 [2,1,0,10,8,6,0,0,7,11,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step154472 : Forces 13 101 11 [2,1,0,10,8,6,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step236032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236034⟩, step236035⟩, True.intro⟩, step236036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236037 : Forces 13 101 12 [2,1,0,0,8,6,10,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step236038 : Forces 13 101 12 [2,1,11,0,8,6,10,0,7,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step331632 : Forces 13 101 13 [2,1,0,11,8,6,10,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331633 : Forces 13 101 13 [2,1,12,11,8,6,10,0,7,0,4,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step331634 : Forces 13 101 13 [2,1,0,11,8,6,10,12,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step331635 : Forces 13 101 13 [2,1,0,11,8,6,10,0,7,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236039 : Forces 13 101 12 [2,1,0,11,8,6,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331634⟩, True.intro⟩, step331635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331636 : Forces 13 101 13 [2,1,0,0,8,6,10,11,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331637 : Forces 13 101 13 [2,1,12,0,8,6,10,11,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step331638 : Forces 13 101 13 [2,1,0,12,8,6,10,11,7,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step331639 : Forces 13 101 13 [2,1,0,0,8,6,10,11,7,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step236040 : Forces 13 101 12 [2,1,0,0,8,6,10,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step331636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331637⟩, step331638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236041 : Forces 13 101 12 [2,1,0,0,8,6,10,0,7,11,4,5] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step154473 : Forces 13 101 11 [2,1,0,0,8,6,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step236037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236038⟩, step236039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236040⟩, True.intro⟩, step236041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236042 : Forces 13 101 12 [2,1,0,0,8,6,0,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step236043 : Forces 13 101 12 [2,1,11,0,8,6,0,10,7,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step331640 : Forces 13 101 13 [2,1,0,11,8,6,0,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step331641 : Forces 13 101 13 [2,1,12,11,8,6,0,10,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step331642 : Forces 13 101 13 [2,1,0,11,8,6,12,10,7,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step331643 : Forces 13 101 13 [2,1,0,11,8,6,0,10,7,12,4,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step236044 : Forces 13 101 12 [2,1,0,11,8,6,0,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step331640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331642⟩, True.intro⟩, True.intro⟩, step331643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236045 : Forces 13 101 12 [2,1,0,0,8,6,11,10,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step236046 : Forces 13 101 12 [2,1,0,0,8,6,0,10,7,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step154474 : Forces 13 101 11 [2,1,0,0,8,6,0,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step236042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236043⟩, step236044⟩, True.intro⟩, True.intro⟩, step236045⟩, True.intro⟩, True.intro⟩, step236046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154475 : Forces 13 101 11 [2,1,0,0,8,6,0,0,7,10,4,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step91197 : Forces 13 101 10 [2,1,0,0,8,6,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step154470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154471⟩, step154472⟩, True.intro⟩, True.intro⟩, step154473⟩, step154474⟩, True.intro⟩, step154475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44118 : Forces 13 101 9 [2,1,0,0,8,6,0,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91197
  decide +kernel

theorem step154476 : Forces 13 101 11 [2,1,0,0,0,6,8,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step154477 : Forces 13 101 11 [2,1,10,0,0,6,8,0,7,0,4,5] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(1428,p 0x52942108162108),(1429,p 0x8420294a)] ?_
  decide +kernel

theorem step236047 : Forces 13 101 12 [2,1,0,10,0,6,8,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236048 : Forces 13 101 12 [2,1,11,10,0,6,8,0,7,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step331644 : Forces 13 101 13 [2,1,0,10,11,6,8,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331645 : Forces 13 101 13 [2,1,12,10,11,6,8,0,7,0,4,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step331646 : Forces 13 101 13 [2,1,0,10,11,6,8,12,7,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331647 : Forces 13 101 13 [2,1,0,10,11,6,8,0,7,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step236049 : Forces 13 101 12 [2,1,0,10,11,6,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331646⟩, True.intro⟩, step331647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331648 : Forces 13 101 13 [2,1,0,10,0,6,8,11,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331649 : Forces 13 101 13 [2,1,12,10,0,6,8,11,7,0,4,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step331650 : Forces 13 101 13 [2,1,0,10,12,6,8,11,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step331651 : Forces 13 101 13 [2,1,0,10,0,6,8,11,7,12,4,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step236050 : Forces 13 101 12 [2,1,0,10,0,6,8,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step331648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331649⟩, True.intro⟩, step331650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236051 : Forces 13 101 12 [2,1,0,10,0,6,8,0,7,11,4,5] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step154478 : Forces 13 101 11 [2,1,0,10,0,6,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step236047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236048⟩, True.intro⟩, step236049⟩, True.intro⟩, True.intro⟩, step236050⟩, True.intro⟩, step236051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236052 : Forces 13 101 12 [2,1,0,0,10,6,8,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step236053 : Forces 13 101 12 [2,1,11,0,10,6,8,0,7,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step331652 : Forces 13 101 13 [2,1,0,11,10,6,8,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331653 : Forces 13 101 13 [2,1,12,11,10,6,8,0,7,0,4,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step331654 : Forces 13 101 13 [2,1,0,11,10,6,8,12,7,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331655 : Forces 13 101 13 [2,1,0,11,10,6,8,0,7,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step236054 : Forces 13 101 12 [2,1,0,11,10,6,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331654⟩, True.intro⟩, step331655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331656 : Forces 13 101 13 [2,1,0,0,10,6,8,11,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331657 : Forces 13 101 13 [2,1,12,0,10,6,8,11,7,0,4,5] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step331658 : Forces 13 101 13 [2,1,0,12,10,6,8,11,7,0,4,5] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step331659 : Forces 13 101 13 [2,1,0,0,10,6,8,11,7,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step236055 : Forces 13 101 12 [2,1,0,0,10,6,8,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step331656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331657⟩, step331658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236056 : Forces 13 101 12 [2,1,0,0,10,6,8,0,7,11,4,5] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step154479 : Forces 13 101 11 [2,1,0,0,10,6,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step236052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236053⟩, step236054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236055⟩, True.intro⟩, step236056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236057 : Forces 13 101 12 [2,1,0,0,0,6,8,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step236058 : Forces 13 101 12 [2,1,11,0,0,6,8,10,7,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step331660 : Forces 13 101 13 [2,1,0,11,0,6,8,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331661 : Forces 13 101 13 [2,1,12,11,0,6,8,10,7,0,4,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step331662 : Forces 13 101 13 [2,1,0,11,12,6,8,10,7,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331663 : Forces 13 101 13 [2,1,0,11,0,6,8,10,7,12,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step236059 : Forces 13 101 12 [2,1,0,11,0,6,8,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step331660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331661⟩, True.intro⟩, step331662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236060 : Forces 13 101 12 [2,1,0,0,11,6,8,10,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step236061 : Forces 13 101 12 [2,1,0,0,0,6,8,10,7,11,4,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step154480 : Forces 13 101 11 [2,1,0,0,0,6,8,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step236057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236058⟩, step236059⟩, step236060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154481 : Forces 13 101 11 [2,1,0,0,0,6,8,0,7,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step91198 : Forces 13 101 10 [2,1,0,0,0,6,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step154476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154477⟩, step154478⟩, step154479⟩, True.intro⟩, True.intro⟩, step154480⟩, True.intro⟩, step154481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44119 : Forces 13 101 9 [2,1,0,0,0,6,8,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91198
  decide +kernel

theorem step154482 : Forces 13 101 11 [2,1,0,0,0,6,0,8,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step154483 : Forces 13 101 11 [2,1,10,0,0,6,0,8,7,0,4,5] [] Required := by
  refine priced 20 [(1,p 0x19314916a41324e61e68a41852082102),(1,p 0x19314916a41324e61e68841842082102),(2,p 0x5a941ce71a2108),(4,p 0x1ce7162108)] ?_
  decide +kernel

theorem step236062 : Forces 13 101 12 [2,1,0,10,0,6,0,8,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236063 : Forces 13 101 12 [2,1,11,10,0,6,0,8,7,0,4,5] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step331664 : Forces 13 101 13 [2,1,0,10,11,6,0,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step331665 : Forces 13 101 13 [2,1,12,10,11,6,0,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step331666 : Forces 13 101 13 [2,1,0,10,11,6,12,8,7,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331667 : Forces 13 101 13 [2,1,0,10,11,6,0,8,7,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step236064 : Forces 13 101 12 [2,1,0,10,11,6,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step331664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331666⟩, True.intro⟩, True.intro⟩, step331667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331668 : Forces 13 101 13 [2,1,0,10,0,6,11,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331669 : Forces 13 101 13 [2,1,12,10,0,6,11,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step331670 : Forces 13 101 13 [2,1,0,10,12,6,11,8,7,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step331671 : Forces 13 101 13 [2,1,0,10,0,6,11,8,7,12,4,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step236065 : Forces 13 101 12 [2,1,0,10,0,6,11,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step331668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331669⟩, True.intro⟩, step331670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236066 : Forces 13 101 12 [2,1,0,10,0,6,0,8,7,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step154484 : Forces 13 101 11 [2,1,0,10,0,6,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step236062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236063⟩, True.intro⟩, step236064⟩, True.intro⟩, step236065⟩, True.intro⟩, True.intro⟩, step236066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236067 : Forces 13 101 12 [2,1,0,0,10,6,0,8,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step236068 : Forces 13 101 12 [2,1,11,0,10,6,0,8,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step331672 : Forces 13 101 13 [2,1,0,11,10,6,0,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step331673 : Forces 13 101 13 [2,1,12,11,10,6,0,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step331674 : Forces 13 101 13 [2,1,0,11,10,6,12,8,7,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331675 : Forces 13 101 13 [2,1,0,11,10,6,0,8,7,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step236069 : Forces 13 101 12 [2,1,0,11,10,6,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step331672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331674⟩, True.intro⟩, True.intro⟩, step331675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331676 : Forces 13 101 13 [2,1,0,0,10,6,11,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331677 : Forces 13 101 13 [2,1,12,0,10,6,11,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step331678 : Forces 13 101 13 [2,1,0,12,10,6,11,8,7,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step331679 : Forces 13 101 13 [2,1,0,0,10,6,11,8,7,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step236070 : Forces 13 101 12 [2,1,0,0,10,6,11,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step331676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331677⟩, step331678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236071 : Forces 13 101 12 [2,1,0,0,10,6,0,8,7,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step154485 : Forces 13 101 11 [2,1,0,0,10,6,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step236067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236068⟩, step236069⟩, True.intro⟩, True.intro⟩, step236070⟩, True.intro⟩, True.intro⟩, step236071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236072 : Forces 13 101 12 [2,1,0,0,0,6,10,8,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step236073 : Forces 13 101 12 [2,1,11,0,0,6,10,8,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step331680 : Forces 13 101 13 [2,1,0,11,0,6,10,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331681 : Forces 13 101 13 [2,1,12,11,0,6,10,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step331682 : Forces 13 101 13 [2,1,0,11,12,6,10,8,7,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331683 : Forces 13 101 13 [2,1,0,11,0,6,10,8,7,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236074 : Forces 13 101 12 [2,1,0,11,0,6,10,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step331680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331681⟩, True.intro⟩, step331682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331684 : Forces 13 101 13 [2,1,0,0,11,6,10,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331685 : Forces 13 101 13 [2,1,12,0,11,6,10,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step331686 : Forces 13 101 13 [2,1,0,12,11,6,10,8,7,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step331687 : Forces 13 101 13 [2,1,0,0,11,6,10,8,7,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236075 : Forces 13 101 12 [2,1,0,0,11,6,10,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step331684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331685⟩, step331686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236076 : Forces 13 101 12 [2,1,0,0,0,6,10,8,7,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step154486 : Forces 13 101 11 [2,1,0,0,0,6,10,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step236072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236073⟩, step236074⟩, step236075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154487 : Forces 13 101 11 [2,1,0,0,0,6,0,8,7,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step91199 : Forces 13 101 10 [2,1,0,0,0,6,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step154482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154483⟩, step154484⟩, step154485⟩, True.intro⟩, step154486⟩, True.intro⟩, True.intro⟩, step154487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44120 : Forces 13 101 9 [2,1,0,0,0,6,0,8,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91199
  decide +kernel

theorem step44121 : Forces 13 101 9 [2,1,0,0,0,6,0,0,7,8,4,5] [] Required := by
  refine priced 5 [(1,p 0xaa241cc3cd24418818c2)] ?_
  decide +kernel

theorem step19670 : Forces 13 101 8 [2,1,0,0,0,6,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step44115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44116⟩, step44117⟩, step44118⟩, True.intro⟩, step44119⟩, step44120⟩, True.intro⟩, step44121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44122 : Forces 13 101 9 [2,1,0,0,0,6,0,0,0,7,4,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44123 : Forces 13 101 9 [2,1,8,0,0,6,0,0,0,7,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44124 : Forces 13 101 9 [2,1,0,8,0,6,0,0,0,7,4,5] [] Required := by
  refine priced 10002 [(833,p 0x1955120e61e314824418820c2),(834,p 0x174d120e61a314824418820c2),(1666,p 0x1344739c294a),(834,p 0x44739c294a)] ?_
  decide +kernel

theorem step44125 : Forces 13 101 9 [2,1,0,0,8,6,0,0,0,7,4,5] [] Required := by
  refine priced 10000 [(3333,p 0xaa278e730b1c318818c2),(3334,p 0x1344739c2108),(3333,p 0x4210)] ?_
  decide +kernel

theorem step44126 : Forces 13 101 9 [2,1,0,0,0,6,8,0,0,7,4,5] [] Required := by
  refine priced 9 [(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a2420e3491c318818c2),(2,p 0x132108162108)] ?_
  decide +kernel

theorem step154488 : Forces 13 101 11 [2,1,0,0,0,6,0,8,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step154489 : Forces 13 101 11 [2,1,10,0,0,6,0,8,0,7,4,5] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step154490 : Forces 13 101 11 [2,1,0,10,0,6,0,8,0,7,4,5] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step154491 : Forces 13 101 11 [2,1,0,0,10,6,0,8,0,7,4,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step154492 : Forces 13 101 11 [2,1,0,0,0,6,10,8,0,7,4,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step154493 : Forces 13 101 11 [2,1,0,0,0,6,0,8,10,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step91200 : Forces 13 101 10 [2,1,0,0,0,6,0,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step154488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154489⟩, step154490⟩, step154491⟩, True.intro⟩, step154492⟩, True.intro⟩, step154493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44127 : Forces 13 101 9 [2,1,0,0,0,6,0,8,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step91200
  decide +kernel

theorem step44128 : Forces 13 101 9 [2,1,0,0,0,6,0,0,8,7,4,5] [] Required := by
  refine priced 5 [(1,p 0xaa241cc3cd24418818c2)] ?_
  decide +kernel

theorem step19671 : Forces 13 101 8 [2,1,0,0,0,6,0,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step44122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44123⟩, step44124⟩, step44125⟩, True.intro⟩, step44126⟩, step44127⟩, step44128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19672 : Forces 13 101 8 [2,1,0,0,0,0,6,0,0,0,4,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19673 : Forces 13 101 8 [2,1,7,0,0,0,6,0,0,0,4,5] [] Required := by
  refine priced 16 [(2,p 0x6594c941c89e58a41852082102),(1,p 0x5d344841c7962108),(1,p 0x55344841c7962108),(1,p 0x55321081a294a),(1,p 0x4c8420294a)] ?_
  decide +kernel

end Pure13L101
