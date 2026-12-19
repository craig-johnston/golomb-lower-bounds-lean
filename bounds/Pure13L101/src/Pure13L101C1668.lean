import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89284 : Forces 13 101 10 [1,7,0,0,0,0,4,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step151822 : Forces 13 101 11 [1,7,9,0,0,0,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step232019 : Forces 13 101 12 [1,7,9,10,0,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step326613 : Forces 13 101 13 [1,7,9,10,11,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326614 : Forces 13 101 13 [1,7,9,10,11,12,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step326615 : Forces 13 101 13 [1,7,9,10,11,0,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step326616 : Forces 13 101 13 [1,7,9,10,11,0,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232020 : Forces 13 101 12 [1,7,9,10,11,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326614⟩, True.intro⟩, step326615⟩, True.intro⟩, step326616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326617 : Forces 13 101 13 [1,7,9,10,0,11,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step326618 : Forces 13 101 13 [1,7,9,10,12,11,4,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step326619 : Forces 13 101 13 [1,7,9,10,0,11,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step326620 : Forces 13 101 13 [1,7,9,10,0,11,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232021 : Forces 13 101 12 [1,7,9,10,0,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326618⟩, True.intro⟩, True.intro⟩, step326619⟩, True.intro⟩, step326620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232022 : Forces 13 101 12 [1,7,9,10,0,0,4,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step232023 : Forces 13 101 12 [1,7,9,10,0,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151823 : Forces 13 101 11 [1,7,9,10,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232020⟩, step232021⟩, True.intro⟩, step232022⟩, True.intro⟩, step232023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232024 : Forces 13 101 12 [1,7,9,0,10,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step326621 : Forces 13 101 13 [1,7,9,11,10,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326622 : Forces 13 101 13 [1,7,9,11,10,12,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step326623 : Forces 13 101 13 [1,7,9,11,10,0,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step326624 : Forces 13 101 13 [1,7,9,11,10,0,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232025 : Forces 13 101 12 [1,7,9,11,10,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326622⟩, True.intro⟩, step326623⟩, True.intro⟩, step326624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326625 : Forces 13 101 13 [1,7,9,0,10,11,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step326626 : Forces 13 101 13 [1,7,9,12,10,11,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step326627 : Forces 13 101 13 [1,7,9,0,10,11,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step326628 : Forces 13 101 13 [1,7,9,0,10,11,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232026 : Forces 13 101 12 [1,7,9,0,10,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326627⟩, True.intro⟩, step326628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232027 : Forces 13 101 12 [1,7,9,0,10,0,4,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step232028 : Forces 13 101 12 [1,7,9,0,10,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151824 : Forces 13 101 11 [1,7,9,0,10,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232025⟩, True.intro⟩, step232026⟩, True.intro⟩, step232027⟩, True.intro⟩, step232028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232029 : Forces 13 101 12 [1,7,9,0,0,10,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step326629 : Forces 13 101 13 [1,7,9,11,0,10,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392914 : Forces 13 101 14 [1,7,9,11,12,10,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step392915 : Forces 13 101 14 [1,7,9,11,12,10,4,13,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step392916 : Forces 13 101 14 [1,7,9,11,12,10,4,0,6,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step326630 : Forces 13 101 13 [1,7,9,11,12,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step392914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392915⟩, True.intro⟩, step392916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326631 : Forces 13 101 13 [1,7,9,11,0,10,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step326632 : Forces 13 101 13 [1,7,9,11,0,10,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232030 : Forces 13 101 12 [1,7,9,11,0,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326630⟩, True.intro⟩, True.intro⟩, step326631⟩, True.intro⟩, step326632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326633 : Forces 13 101 13 [1,7,9,0,11,10,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step326634 : Forces 13 101 13 [1,7,9,12,11,10,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step326635 : Forces 13 101 13 [1,7,9,0,11,10,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step326636 : Forces 13 101 13 [1,7,9,0,11,10,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232031 : Forces 13 101 12 [1,7,9,0,11,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326635⟩, True.intro⟩, step326636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232032 : Forces 13 101 12 [1,7,9,0,0,10,4,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step232033 : Forces 13 101 12 [1,7,9,0,0,10,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151825 : Forces 13 101 11 [1,7,9,0,0,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232030⟩, step232031⟩, True.intro⟩, True.intro⟩, step232032⟩, True.intro⟩, step232033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151826 : Forces 13 101 11 [1,7,9,0,0,0,4,10,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step151827 : Forces 13 101 11 [1,7,9,0,0,0,4,0,6,10,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step89285 : Forces 13 101 10 [1,7,9,0,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151823⟩, step151824⟩, step151825⟩, True.intro⟩, step151826⟩, True.intro⟩, step151827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151828 : Forces 13 101 11 [1,7,0,9,0,0,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step232034 : Forces 13 101 12 [1,7,10,9,0,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step326637 : Forces 13 101 13 [1,7,10,9,11,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326638 : Forces 13 101 13 [1,7,10,9,11,12,4,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step326639 : Forces 13 101 13 [1,7,10,9,11,0,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step326640 : Forces 13 101 13 [1,7,10,9,11,0,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232035 : Forces 13 101 12 [1,7,10,9,11,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326638⟩, True.intro⟩, step326639⟩, True.intro⟩, step326640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326641 : Forces 13 101 13 [1,7,10,9,0,11,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step326642 : Forces 13 101 13 [1,7,10,9,12,11,4,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step326643 : Forces 13 101 13 [1,7,10,9,0,11,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step326644 : Forces 13 101 13 [1,7,10,9,0,11,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232036 : Forces 13 101 12 [1,7,10,9,0,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326642⟩, True.intro⟩, True.intro⟩, step326643⟩, True.intro⟩, step326644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232037 : Forces 13 101 12 [1,7,10,9,0,0,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step232038 : Forces 13 101 12 [1,7,10,9,0,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step151829 : Forces 13 101 11 [1,7,10,9,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232035⟩, step232036⟩, True.intro⟩, step232037⟩, True.intro⟩, step232038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232039 : Forces 13 101 12 [1,7,0,9,10,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step232040 : Forces 13 101 12 [1,7,11,9,10,0,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step326645 : Forces 13 101 13 [1,7,0,9,10,11,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326646 : Forces 13 101 13 [1,7,12,9,10,11,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step392917 : Forces 13 101 14 [1,7,0,9,10,11,4,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392918 : Forces 13 101 14 [1,7,13,9,10,11,4,12,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step392919 : Forces 13 101 14 [1,7,0,9,10,11,4,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326647 : Forces 13 101 13 [1,7,0,9,10,11,4,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step392917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326648 : Forces 13 101 13 [1,7,0,9,10,11,4,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step232041 : Forces 13 101 12 [1,7,0,9,10,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326647⟩, True.intro⟩, step326648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326649 : Forces 13 101 13 [1,7,0,9,10,0,4,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326650 : Forces 13 101 13 [1,7,12,9,10,0,4,11,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step392920 : Forces 13 101 14 [1,7,0,9,10,12,4,11,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392921 : Forces 13 101 14 [1,7,13,9,10,12,4,11,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step392922 : Forces 13 101 14 [1,7,0,9,10,12,4,11,6,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step326651 : Forces 13 101 13 [1,7,0,9,10,12,4,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step392920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326652 : Forces 13 101 13 [1,7,0,9,10,0,4,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step232042 : Forces 13 101 12 [1,7,0,9,10,0,4,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step326649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326650⟩, True.intro⟩, True.intro⟩, step326651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232043 : Forces 13 101 12 [1,7,0,9,10,0,4,0,6,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a24318818c2)] ?_
  decide +kernel

theorem step151830 : Forces 13 101 11 [1,7,0,9,10,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232040⟩, True.intro⟩, True.intro⟩, step232041⟩, True.intro⟩, step232042⟩, True.intro⟩, step232043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232044 : Forces 13 101 12 [1,7,0,9,0,10,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step326653 : Forces 13 101 13 [1,7,11,9,0,10,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392923 : Forces 13 101 14 [1,7,11,9,12,10,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step392924 : Forces 13 101 14 [1,7,11,9,12,10,4,13,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step392925 : Forces 13 101 14 [1,7,11,9,12,10,4,0,6,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step326654 : Forces 13 101 13 [1,7,11,9,12,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step392923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392924⟩, True.intro⟩, step392925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326655 : Forces 13 101 13 [1,7,11,9,0,10,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step326656 : Forces 13 101 13 [1,7,11,9,0,10,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step232045 : Forces 13 101 12 [1,7,11,9,0,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326654⟩, True.intro⟩, True.intro⟩, step326655⟩, True.intro⟩, step326656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326657 : Forces 13 101 13 [1,7,0,9,11,10,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326658 : Forces 13 101 13 [1,7,12,9,11,10,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step392926 : Forces 13 101 14 [1,7,0,9,11,10,4,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392927 : Forces 13 101 14 [1,7,13,9,11,10,4,12,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step392928 : Forces 13 101 14 [1,7,0,9,11,10,4,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326659 : Forces 13 101 13 [1,7,0,9,11,10,4,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step392926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326660 : Forces 13 101 13 [1,7,0,9,11,10,4,0,6,12,3,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step232046 : Forces 13 101 12 [1,7,0,9,11,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326659⟩, True.intro⟩, step326660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326661 : Forces 13 101 13 [1,7,0,9,0,10,4,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step326662 : Forces 13 101 13 [1,7,12,9,0,10,4,11,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step326663 : Forces 13 101 13 [1,7,0,9,12,10,4,11,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step326664 : Forces 13 101 13 [1,7,0,9,0,10,4,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step232047 : Forces 13 101 12 [1,7,0,9,0,10,4,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step326661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326662⟩, True.intro⟩, step326663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232048 : Forces 13 101 12 [1,7,0,9,0,10,4,0,6,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151831 : Forces 13 101 11 [1,7,0,9,0,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232045⟩, True.intro⟩, step232046⟩, True.intro⟩, True.intro⟩, step232047⟩, True.intro⟩, step232048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232049 : Forces 13 101 12 [1,7,0,9,0,0,4,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step232050 : Forces 13 101 12 [1,7,11,9,0,0,4,10,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step232051 : Forces 13 101 12 [1,7,0,9,11,0,4,10,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step326665 : Forces 13 101 13 [1,7,0,9,0,11,4,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step326666 : Forces 13 101 13 [1,7,12,9,0,11,4,10,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step392929 : Forces 13 101 14 [1,7,0,9,12,11,4,10,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392930 : Forces 13 101 14 [1,7,13,9,12,11,4,10,6,0,3,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step392931 : Forces 13 101 14 [1,7,0,9,12,11,4,10,6,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step326667 : Forces 13 101 13 [1,7,0,9,12,11,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step392929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326668 : Forces 13 101 13 [1,7,0,9,0,11,4,10,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step232052 : Forces 13 101 12 [1,7,0,9,0,11,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step326665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326666⟩, True.intro⟩, step326667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232053 : Forces 13 101 12 [1,7,0,9,0,0,4,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step151832 : Forces 13 101 11 [1,7,0,9,0,0,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step232049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232050⟩, True.intro⟩, step232051⟩, step232052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151833 : Forces 13 101 11 [1,7,0,9,0,0,4,0,6,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c79e294824318818c2)] ?_
  decide +kernel

theorem step89286 : Forces 13 101 10 [1,7,0,9,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151829⟩, True.intro⟩, step151830⟩, step151831⟩, True.intro⟩, step151832⟩, True.intro⟩, step151833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151834 : Forces 13 101 11 [1,7,0,0,9,0,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step232054 : Forces 13 101 12 [1,7,10,0,9,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step326669 : Forces 13 101 13 [1,7,10,11,9,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326670 : Forces 13 101 13 [1,7,10,11,9,12,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step326671 : Forces 13 101 13 [1,7,10,11,9,0,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step326672 : Forces 13 101 13 [1,7,10,11,9,0,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232055 : Forces 13 101 12 [1,7,10,11,9,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326670⟩, True.intro⟩, step326671⟩, True.intro⟩, step326672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326673 : Forces 13 101 13 [1,7,10,0,9,11,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step392932 : Forces 13 101 14 [1,7,10,12,9,11,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step392933 : Forces 13 101 14 [1,7,10,12,9,11,4,13,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step392934 : Forces 13 101 14 [1,7,10,12,9,11,4,0,6,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step326674 : Forces 13 101 13 [1,7,10,12,9,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step392932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392933⟩, True.intro⟩, step392934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326675 : Forces 13 101 13 [1,7,10,0,9,11,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step326676 : Forces 13 101 13 [1,7,10,0,9,11,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232056 : Forces 13 101 12 [1,7,10,0,9,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326675⟩, True.intro⟩, step326676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232057 : Forces 13 101 12 [1,7,10,0,9,0,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step232058 : Forces 13 101 12 [1,7,10,0,9,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step151835 : Forces 13 101 11 [1,7,10,0,9,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232055⟩, True.intro⟩, step232056⟩, True.intro⟩, step232057⟩, True.intro⟩, step232058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232059 : Forces 13 101 12 [1,7,0,10,9,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step232060 : Forces 13 101 12 [1,7,11,10,9,0,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step326677 : Forces 13 101 13 [1,7,0,10,9,11,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326678 : Forces 13 101 13 [1,7,12,10,9,11,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step392935 : Forces 13 101 14 [1,7,0,10,9,11,4,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392936 : Forces 13 101 14 [1,7,13,10,9,11,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step392937 : Forces 13 101 14 [1,7,0,10,9,11,4,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326679 : Forces 13 101 13 [1,7,0,10,9,11,4,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step392935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326680 : Forces 13 101 13 [1,7,0,10,9,11,4,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step232061 : Forces 13 101 12 [1,7,0,10,9,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326679⟩, True.intro⟩, step326680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326681 : Forces 13 101 13 [1,7,0,10,9,0,4,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326682 : Forces 13 101 13 [1,7,12,10,9,0,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step326683 : Forces 13 101 13 [1,7,0,10,9,12,4,11,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step326684 : Forces 13 101 13 [1,7,0,10,9,0,4,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step232062 : Forces 13 101 12 [1,7,0,10,9,0,4,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step326681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326682⟩, True.intro⟩, True.intro⟩, step326683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232063 : Forces 13 101 12 [1,7,0,10,9,0,4,0,6,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a24318818c2)] ?_
  decide +kernel

theorem step151836 : Forces 13 101 11 [1,7,0,10,9,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232060⟩, True.intro⟩, True.intro⟩, step232061⟩, True.intro⟩, step232062⟩, True.intro⟩, step232063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232064 : Forces 13 101 12 [1,7,0,0,9,10,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step232065 : Forces 13 101 12 [1,7,11,0,9,10,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step326685 : Forces 13 101 13 [1,7,0,11,9,10,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326686 : Forces 13 101 13 [1,7,12,11,9,10,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step392938 : Forces 13 101 14 [1,7,0,11,9,10,4,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392939 : Forces 13 101 14 [1,7,13,11,9,10,4,12,6,0,3,2] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step392940 : Forces 13 101 14 [1,7,0,11,9,10,4,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326687 : Forces 13 101 13 [1,7,0,11,9,10,4,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step392938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326688 : Forces 13 101 13 [1,7,0,11,9,10,4,0,6,12,3,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step232066 : Forces 13 101 12 [1,7,0,11,9,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326687⟩, True.intro⟩, step326688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326689 : Forces 13 101 13 [1,7,0,0,9,10,4,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step326690 : Forces 13 101 13 [1,7,12,0,9,10,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step326691 : Forces 13 101 13 [1,7,0,12,9,10,4,11,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step326692 : Forces 13 101 13 [1,7,0,0,9,10,4,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step232067 : Forces 13 101 12 [1,7,0,0,9,10,4,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step326689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326690⟩, step326691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232068 : Forces 13 101 12 [1,7,0,0,9,10,4,0,6,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151837 : Forces 13 101 11 [1,7,0,0,9,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232065⟩, step232066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232067⟩, True.intro⟩, step232068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232069 : Forces 13 101 12 [1,7,0,0,9,0,4,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step326693 : Forces 13 101 13 [1,7,11,0,9,0,4,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step392941 : Forces 13 101 14 [1,7,11,12,9,0,4,10,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step442689 : Forces 13 101 16 [1,7,11,12,9,13,4,10,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step442690 : Forces 13 101 16 [1,7,11,12,9,13,4,10,6,15,3,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step427482 : Forces 13 101 15 [1,7,11,12,9,13,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step442689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392942 : Forces 13 101 14 [1,7,11,12,9,13,4,10,6,0,3,2] [] Required := by
  refine advance 6 8 ?_ step427482
  decide +kernel

theorem step392943 : Forces 13 101 14 [1,7,11,12,9,0,4,10,6,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step326694 : Forces 13 101 13 [1,7,11,12,9,0,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step392941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326695 : Forces 13 101 13 [1,7,11,0,9,12,4,10,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step326696 : Forces 13 101 13 [1,7,11,0,9,0,4,10,6,12,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step232070 : Forces 13 101 12 [1,7,11,0,9,0,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step326693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326694⟩, True.intro⟩, step326695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232071 : Forces 13 101 12 [1,7,0,11,9,0,4,10,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step232072 : Forces 13 101 12 [1,7,0,0,9,11,4,10,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step232073 : Forces 13 101 12 [1,7,0,0,9,0,4,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step151838 : Forces 13 101 11 [1,7,0,0,9,0,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step232069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232070⟩, step232071⟩, True.intro⟩, step232072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151839 : Forces 13 101 11 [1,7,0,0,9,0,4,0,6,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step89287 : Forces 13 101 10 [1,7,0,0,9,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151835⟩, step151836⟩, True.intro⟩, step151837⟩, True.intro⟩, step151838⟩, True.intro⟩, step151839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151840 : Forces 13 101 11 [1,7,0,0,0,9,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step232074 : Forces 13 101 12 [1,7,10,0,0,9,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step326697 : Forces 13 101 13 [1,7,10,11,0,9,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step326698 : Forces 13 101 13 [1,7,10,11,12,9,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step326699 : Forces 13 101 13 [1,7,10,11,0,9,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step326700 : Forces 13 101 13 [1,7,10,11,0,9,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232075 : Forces 13 101 12 [1,7,10,11,0,9,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326698⟩, True.intro⟩, True.intro⟩, step326699⟩, True.intro⟩, step326700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326701 : Forces 13 101 13 [1,7,10,0,11,9,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step427483 : Forces 13 101 15 [1,7,10,12,11,9,4,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427484 : Forces 13 101 15 [1,7,10,12,11,9,4,14,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step427485 : Forces 13 101 15 [1,7,10,12,11,9,4,0,6,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step392944 : Forces 13 101 14 [1,7,10,12,11,9,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step427483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427484⟩, True.intro⟩, step427485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326702 : Forces 13 101 13 [1,7,10,12,11,9,4,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392944
  decide +kernel

theorem step326703 : Forces 13 101 13 [1,7,10,0,11,9,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step326704 : Forces 13 101 13 [1,7,10,0,11,9,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232076 : Forces 13 101 12 [1,7,10,0,11,9,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326703⟩, True.intro⟩, step326704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232077 : Forces 13 101 12 [1,7,10,0,0,9,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step232078 : Forces 13 101 12 [1,7,10,0,0,9,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step151841 : Forces 13 101 11 [1,7,10,0,0,9,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232075⟩, step232076⟩, True.intro⟩, True.intro⟩, step232077⟩, True.intro⟩, step232078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232079 : Forces 13 101 12 [1,7,0,10,0,9,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step326705 : Forces 13 101 13 [1,7,11,10,0,9,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step326706 : Forces 13 101 13 [1,7,11,10,12,9,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step326707 : Forces 13 101 13 [1,7,11,10,0,9,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step326708 : Forces 13 101 13 [1,7,11,10,0,9,4,0,6,12,3,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step232080 : Forces 13 101 12 [1,7,11,10,0,9,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326706⟩, True.intro⟩, True.intro⟩, step326707⟩, True.intro⟩, step326708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326709 : Forces 13 101 13 [1,7,0,10,11,9,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326710 : Forces 13 101 13 [1,7,12,10,11,9,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step427486 : Forces 13 101 15 [1,7,0,10,11,9,4,12,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427487 : Forces 13 101 15 [1,7,14,10,11,9,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step427488 : Forces 13 101 15 [1,7,0,10,11,9,4,12,6,14,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step392945 : Forces 13 101 14 [1,7,0,10,11,9,4,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step427486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326711 : Forces 13 101 13 [1,7,0,10,11,9,4,12,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392945
  decide +kernel

theorem step326712 : Forces 13 101 13 [1,7,0,10,11,9,4,0,6,12,3,2] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step232081 : Forces 13 101 12 [1,7,0,10,11,9,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326711⟩, True.intro⟩, step326712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326713 : Forces 13 101 13 [1,7,0,10,0,9,4,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step326714 : Forces 13 101 13 [1,7,12,10,0,9,4,11,6,0,3,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step326715 : Forces 13 101 13 [1,7,0,10,12,9,4,11,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step326716 : Forces 13 101 13 [1,7,0,10,0,9,4,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step232082 : Forces 13 101 12 [1,7,0,10,0,9,4,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step326713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326714⟩, True.intro⟩, step326715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232083 : Forces 13 101 12 [1,7,0,10,0,9,4,0,6,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e294824318818c2),(1,p 0x1321071e294824318818c2)] ?_
  decide +kernel

theorem step151842 : Forces 13 101 11 [1,7,0,10,0,9,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232080⟩, True.intro⟩, step232081⟩, True.intro⟩, True.intro⟩, step232082⟩, True.intro⟩, step232083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232084 : Forces 13 101 12 [1,7,0,0,10,9,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step232085 : Forces 13 101 12 [1,7,11,0,10,9,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step326717 : Forces 13 101 13 [1,7,0,11,10,9,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326718 : Forces 13 101 13 [1,7,12,11,10,9,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step427489 : Forces 13 101 15 [1,7,0,11,10,9,4,12,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427490 : Forces 13 101 15 [1,7,14,11,10,9,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step427491 : Forces 13 101 15 [1,7,0,11,10,9,4,12,6,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step392946 : Forces 13 101 14 [1,7,0,11,10,9,4,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step427489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326719 : Forces 13 101 13 [1,7,0,11,10,9,4,12,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392946
  decide +kernel

theorem step326720 : Forces 13 101 13 [1,7,0,11,10,9,4,0,6,12,3,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step232086 : Forces 13 101 12 [1,7,0,11,10,9,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326719⟩, True.intro⟩, step326720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326721 : Forces 13 101 13 [1,7,0,0,10,9,4,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step326722 : Forces 13 101 13 [1,7,12,0,10,9,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step427492 : Forces 13 101 15 [1,7,0,12,10,9,4,11,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427493 : Forces 13 101 15 [1,7,14,12,10,9,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step427494 : Forces 13 101 15 [1,7,0,12,10,9,4,11,6,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step392947 : Forces 13 101 14 [1,7,0,12,10,9,4,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step427492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326723 : Forces 13 101 13 [1,7,0,12,10,9,4,11,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392947
  decide +kernel

theorem step326724 : Forces 13 101 13 [1,7,0,0,10,9,4,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step232087 : Forces 13 101 12 [1,7,0,0,10,9,4,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step326721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326722⟩, step326723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232088 : Forces 13 101 12 [1,7,0,0,10,9,4,0,6,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] ?_
  decide +kernel

theorem step151843 : Forces 13 101 11 [1,7,0,0,10,9,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232085⟩, step232086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232087⟩, True.intro⟩, step232088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232089 : Forces 13 101 12 [1,7,0,0,0,9,4,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step326725 : Forces 13 101 13 [1,7,11,0,0,9,4,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step326726 : Forces 13 101 13 [1,7,11,12,0,9,4,10,6,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step442691 : Forces 13 101 16 [1,7,11,0,12,9,4,10,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450401 : Forces 13 101 18 [1,7,11,15,12,9,4,10,6,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450402 : Forces 13 101 18 [1,7,11,15,12,9,4,10,6,17,3,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step448744 : Forces 13 101 17 [1,7,11,15,12,9,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step450401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442692 : Forces 13 101 16 [1,7,11,15,12,9,4,10,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step448744
  decide +kernel

theorem step442693 : Forces 13 101 16 [1,7,11,0,12,9,4,10,6,15,3,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step427495 : Forces 13 101 15 [1,7,11,0,12,9,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step442691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392948 : Forces 13 101 14 [1,7,11,0,12,9,4,10,6,0,3,2] [] Required := by
  refine advance 6 8 ?_ step427495
  decide +kernel

theorem step326727 : Forces 13 101 13 [1,7,11,0,12,9,4,10,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392948
  decide +kernel

theorem step326728 : Forces 13 101 13 [1,7,11,0,0,9,4,10,6,12,3,2] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step232090 : Forces 13 101 12 [1,7,11,0,0,9,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step326725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326726⟩, step326727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326729 : Forces 13 101 13 [1,7,0,11,0,9,4,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step326730 : Forces 13 101 13 [1,7,12,11,0,9,4,10,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step326731 : Forces 13 101 13 [1,7,0,11,12,9,4,10,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step326732 : Forces 13 101 13 [1,7,0,11,0,9,4,10,6,12,3,2] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step232091 : Forces 13 101 12 [1,7,0,11,0,9,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step326729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326730⟩, True.intro⟩, step326731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232092 : Forces 13 101 12 [1,7,0,0,11,9,4,10,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step232093 : Forces 13 101 12 [1,7,0,0,0,9,4,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step151844 : Forces 13 101 11 [1,7,0,0,0,9,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step232089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232090⟩, step232091⟩, step232092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151845 : Forces 13 101 11 [1,7,0,0,0,9,4,0,6,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step89288 : Forces 13 101 10 [1,7,0,0,0,9,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151841⟩, step151842⟩, step151843⟩, True.intro⟩, True.intro⟩, step151844⟩, True.intro⟩, step151845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151846 : Forces 13 101 11 [1,7,0,0,0,0,4,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step232094 : Forces 13 101 12 [1,7,10,0,0,0,4,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step326733 : Forces 13 101 13 [1,7,10,11,0,0,4,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step427496 : Forces 13 101 15 [1,7,10,11,12,0,4,9,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427497 : Forces 13 101 15 [1,7,10,11,12,14,4,9,6,0,3,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step427498 : Forces 13 101 15 [1,7,10,11,12,0,4,9,6,14,3,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step392949 : Forces 13 101 14 [1,7,10,11,12,0,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step427496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326734 : Forces 13 101 13 [1,7,10,11,12,0,4,9,6,0,3,2] [] Required := by
  refine advance 6 8 ?_ step392949
  decide +kernel

theorem step427499 : Forces 13 101 15 [1,7,10,11,0,12,4,9,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427500 : Forces 13 101 15 [1,7,10,11,14,12,4,9,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step427501 : Forces 13 101 15 [1,7,10,11,0,12,4,9,6,14,3,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step392950 : Forces 13 101 14 [1,7,10,11,0,12,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step427499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326735 : Forces 13 101 13 [1,7,10,11,0,12,4,9,6,0,3,2] [] Required := by
  refine advance 6 8 ?_ step392950
  decide +kernel

theorem step326736 : Forces 13 101 13 [1,7,10,11,0,0,4,9,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232095 : Forces 13 101 12 [1,7,10,11,0,0,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step326733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326734⟩, step326735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326737 : Forces 13 101 13 [1,7,10,0,11,0,4,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step427502 : Forces 13 101 15 [1,7,10,12,11,0,4,9,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427503 : Forces 13 101 15 [1,7,10,12,11,14,4,9,6,0,3,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step427504 : Forces 13 101 15 [1,7,10,12,11,0,4,9,6,14,3,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step392951 : Forces 13 101 14 [1,7,10,12,11,0,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step427502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326738 : Forces 13 101 13 [1,7,10,12,11,0,4,9,6,0,3,2] [] Required := by
  refine advance 6 8 ?_ step392951
  decide +kernel

theorem step427505 : Forces 13 101 15 [1,7,10,0,11,12,4,9,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427506 : Forces 13 101 15 [1,7,10,14,11,12,4,9,6,0,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step427507 : Forces 13 101 15 [1,7,10,0,11,12,4,9,6,14,3,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step392952 : Forces 13 101 14 [1,7,10,0,11,12,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step427505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326739 : Forces 13 101 13 [1,7,10,0,11,12,4,9,6,0,3,2] [] Required := by
  refine advance 6 8 ?_ step392952
  decide +kernel

theorem step326740 : Forces 13 101 13 [1,7,10,0,11,0,4,9,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232096 : Forces 13 101 12 [1,7,10,0,11,0,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step326737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326738⟩, True.intro⟩, step326739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232097 : Forces 13 101 12 [1,7,10,0,0,11,4,9,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step232098 : Forces 13 101 12 [1,7,10,0,0,0,4,9,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step151847 : Forces 13 101 11 [1,7,10,0,0,0,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step232094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232095⟩, step232096⟩, step232097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232099 : Forces 13 101 12 [1,7,0,10,0,0,4,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step232100 : Forces 13 101 12 [1,7,11,10,0,0,4,9,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step326741 : Forces 13 101 13 [1,7,0,10,11,0,4,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326742 : Forces 13 101 13 [1,7,12,10,11,0,4,9,6,0,3,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step427508 : Forces 13 101 15 [1,7,0,10,11,12,4,9,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427509 : Forces 13 101 15 [1,7,14,10,11,12,4,9,6,0,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step427510 : Forces 13 101 15 [1,7,0,10,11,12,4,9,6,14,3,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step392953 : Forces 13 101 14 [1,7,0,10,11,12,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step427508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326743 : Forces 13 101 13 [1,7,0,10,11,12,4,9,6,0,3,2] [] Required := by
  refine advance 6 8 ?_ step392953
  decide +kernel

theorem step326744 : Forces 13 101 13 [1,7,0,10,11,0,4,9,6,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232101 : Forces 13 101 12 [1,7,0,10,11,0,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step326741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326742⟩, True.intro⟩, True.intro⟩, step326743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232102 : Forces 13 101 12 [1,7,0,10,0,11,4,9,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step232103 : Forces 13 101 12 [1,7,0,10,0,0,4,9,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step151848 : Forces 13 101 11 [1,7,0,10,0,0,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step232099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232100⟩, True.intro⟩, step232101⟩, step232102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232104 : Forces 13 101 12 [1,7,0,0,10,0,4,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step232105 : Forces 13 101 12 [1,7,11,0,10,0,4,9,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step326745 : Forces 13 101 13 [1,7,0,11,10,0,4,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326746 : Forces 13 101 13 [1,7,12,11,10,0,4,9,6,0,3,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step427511 : Forces 13 101 15 [1,7,0,11,10,12,4,9,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427512 : Forces 13 101 15 [1,7,14,11,10,12,4,9,6,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step427513 : Forces 13 101 15 [1,7,0,11,10,12,4,9,6,14,3,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step392954 : Forces 13 101 14 [1,7,0,11,10,12,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step427511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326747 : Forces 13 101 13 [1,7,0,11,10,12,4,9,6,0,3,2] [] Required := by
  refine advance 6 8 ?_ step392954
  decide +kernel

theorem step326748 : Forces 13 101 13 [1,7,0,11,10,0,4,9,6,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232106 : Forces 13 101 12 [1,7,0,11,10,0,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step326745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326746⟩, True.intro⟩, True.intro⟩, step326747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232107 : Forces 13 101 12 [1,7,0,0,10,11,4,9,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step232108 : Forces 13 101 12 [1,7,0,0,10,0,4,9,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step151849 : Forces 13 101 11 [1,7,0,0,10,0,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step232104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232105⟩, step232106⟩, True.intro⟩, step232107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232109 : Forces 13 101 12 [1,7,0,0,0,10,4,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step232110 : Forces 13 101 12 [1,7,11,0,0,10,4,9,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step326749 : Forces 13 101 13 [1,7,0,11,0,10,4,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step326750 : Forces 13 101 13 [1,7,12,11,0,10,4,9,6,0,3,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step326751 : Forces 13 101 13 [1,7,0,11,12,10,4,9,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step326752 : Forces 13 101 13 [1,7,0,11,0,10,4,9,6,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232111 : Forces 13 101 12 [1,7,0,11,0,10,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step326749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326750⟩, True.intro⟩, step326751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232112 : Forces 13 101 12 [1,7,0,0,11,10,4,9,6,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x326292314818a38f2c418820c2),(555,p 0xc98a48b24318818c2),(3889,p 0x1218c6)] ?_
  decide +kernel

theorem step232113 : Forces 13 101 12 [1,7,0,0,0,10,4,9,6,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151850 : Forces 13 101 11 [1,7,0,0,0,10,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step232109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232110⟩, step232111⟩, step232112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151851 : Forces 13 101 11 [1,7,0,0,0,0,4,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step89289 : Forces 13 101 10 [1,7,0,0,0,0,4,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step151846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151847⟩, step151848⟩, step151849⟩, step151850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89290 : Forces 13 101 10 [1,7,0,0,0,0,4,0,6,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step42987 : Forces 13 101 9 [1,7,0,0,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step89284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89285⟩, step89286⟩, step89287⟩, step89288⟩, True.intro⟩, step89289⟩, True.intro⟩, step89290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19286 : Forces 13 101 8 [1,7,0,0,0,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42987
  decide +kernel

end Pure13L101
