import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43434 : Forces 13 101 9 [1,0,0,0,0,6,7,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step153573 : Forces 13 101 11 [1,8,0,0,0,6,7,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step235043 : Forces 13 101 12 [1,8,10,0,0,6,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step330622 : Forces 13 101 13 [1,8,10,11,0,6,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330623 : Forces 13 101 13 [1,8,10,11,12,6,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step330624 : Forces 13 101 13 [1,8,10,11,0,6,7,12,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step330625 : Forces 13 101 13 [1,8,10,11,0,6,7,0,4,12,3,2] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step235044 : Forces 13 101 12 [1,8,10,11,0,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330623⟩, True.intro⟩, True.intro⟩, step330624⟩, True.intro⟩, step330625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330626 : Forces 13 101 13 [1,8,10,0,11,6,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step428735 : Forces 13 101 15 [1,8,10,12,11,6,7,0,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step428736 : Forces 13 101 15 [1,8,10,12,11,6,7,14,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step428737 : Forces 13 101 15 [1,8,10,12,11,6,7,0,4,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step395224 : Forces 13 101 14 [1,8,10,12,11,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step428735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428736⟩, True.intro⟩, step428737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330627 : Forces 13 101 13 [1,8,10,12,11,6,7,0,4,0,3,2] [] Required := by
  refine advance 5 7 ?_ step395224
  decide +kernel

theorem step330628 : Forces 13 101 13 [1,8,10,0,11,6,7,12,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step330629 : Forces 13 101 13 [1,8,10,0,11,6,7,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step235045 : Forces 13 101 12 [1,8,10,0,11,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330628⟩, True.intro⟩, step330629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235046 : Forces 13 101 12 [1,8,10,0,0,6,7,11,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step235047 : Forces 13 101 12 [1,8,10,0,0,6,7,0,4,11,3,2] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step153574 : Forces 13 101 11 [1,8,10,0,0,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235044⟩, step235045⟩, True.intro⟩, True.intro⟩, step235046⟩, True.intro⟩, step235047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235048 : Forces 13 101 12 [1,8,0,10,0,6,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step330630 : Forces 13 101 13 [1,8,11,10,0,6,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step428738 : Forces 13 101 15 [1,8,11,10,12,6,7,0,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step428739 : Forces 13 101 15 [1,8,11,10,12,6,7,14,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step428740 : Forces 13 101 15 [1,8,11,10,12,6,7,0,4,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step395225 : Forces 13 101 14 [1,8,11,10,12,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step428738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428739⟩, True.intro⟩, step428740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330631 : Forces 13 101 13 [1,8,11,10,12,6,7,0,4,0,3,2] [] Required := by
  refine advance 5 7 ?_ step395225
  decide +kernel

theorem step330632 : Forces 13 101 13 [1,8,11,10,0,6,7,12,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step330633 : Forces 13 101 13 [1,8,11,10,0,6,7,0,4,12,3,2] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step235049 : Forces 13 101 12 [1,8,11,10,0,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330631⟩, True.intro⟩, True.intro⟩, step330632⟩, True.intro⟩, step330633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330634 : Forces 13 101 13 [1,8,0,10,11,6,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330635 : Forces 13 101 13 [1,8,12,10,11,6,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step428741 : Forces 13 101 15 [1,8,0,10,11,6,7,12,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428742 : Forces 13 101 15 [1,8,14,10,11,6,7,12,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step428743 : Forces 13 101 15 [1,8,0,10,11,6,7,12,4,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step395226 : Forces 13 101 14 [1,8,0,10,11,6,7,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step428741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330636 : Forces 13 101 13 [1,8,0,10,11,6,7,12,4,0,3,2] [] Required := by
  refine advance 5 7 ?_ step395226
  decide +kernel

theorem step330637 : Forces 13 101 13 [1,8,0,10,11,6,7,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step235050 : Forces 13 101 12 [1,8,0,10,11,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330636⟩, True.intro⟩, step330637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330638 : Forces 13 101 13 [1,8,0,10,0,6,7,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330639 : Forces 13 101 13 [1,8,12,10,0,6,7,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step330640 : Forces 13 101 13 [1,8,0,10,12,6,7,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step330641 : Forces 13 101 13 [1,8,0,10,0,6,7,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step235051 : Forces 13 101 12 [1,8,0,10,0,6,7,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330639⟩, True.intro⟩, step330640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235052 : Forces 13 101 12 [1,8,0,10,0,6,7,0,4,11,3,2] [] Required := by
  refine priced 10002 [(323,p 0x32520e25061e39482c418820c2),(967,p 0x1325071e314824318818c2),(968,p 0x1321071a294824318818c2)] ?_
  decide +kernel

theorem step153575 : Forces 13 101 11 [1,8,0,10,0,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235049⟩, True.intro⟩, step235050⟩, True.intro⟩, True.intro⟩, step235051⟩, True.intro⟩, step235052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235053 : Forces 13 101 12 [1,8,0,0,10,6,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step330642 : Forces 13 101 13 [1,8,11,0,10,6,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330643 : Forces 13 101 13 [1,8,11,12,10,6,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step330644 : Forces 13 101 13 [1,8,11,0,10,6,7,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step330645 : Forces 13 101 13 [1,8,11,0,10,6,7,0,4,12,3,2] [] Required := by
  refine collision 1 3 8 11 19 ?_
  decide +kernel

theorem step235054 : Forces 13 101 12 [1,8,11,0,10,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330644⟩, True.intro⟩, step330645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330646 : Forces 13 101 13 [1,8,0,11,10,6,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330647 : Forces 13 101 13 [1,8,12,11,10,6,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step330648 : Forces 13 101 13 [1,8,0,11,10,6,7,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step330649 : Forces 13 101 13 [1,8,0,11,10,6,7,0,4,12,3,2] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step235055 : Forces 13 101 12 [1,8,0,11,10,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330648⟩, True.intro⟩, step330649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330650 : Forces 13 101 13 [1,8,0,0,10,6,7,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step428744 : Forces 13 101 15 [1,8,12,0,10,6,7,11,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428745 : Forces 13 101 15 [1,8,12,14,10,6,7,11,4,0,3,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step428746 : Forces 13 101 15 [1,8,12,0,10,6,7,11,4,14,3,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step395227 : Forces 13 101 14 [1,8,12,0,10,6,7,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step428744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330651 : Forces 13 101 13 [1,8,12,0,10,6,7,11,4,0,3,2] [] Required := by
  refine advance 5 7 ?_ step395227
  decide +kernel

theorem step330652 : Forces 13 101 13 [1,8,0,12,10,6,7,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step330653 : Forces 13 101 13 [1,8,0,0,10,6,7,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step235056 : Forces 13 101 12 [1,8,0,0,10,6,7,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330651⟩, step330652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235057 : Forces 13 101 12 [1,8,0,0,10,6,7,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step153576 : Forces 13 101 11 [1,8,0,0,10,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235054⟩, step235055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235056⟩, True.intro⟩, step235057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235058 : Forces 13 101 12 [1,8,0,0,0,6,7,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step330654 : Forces 13 101 13 [1,8,11,0,0,6,7,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step330655 : Forces 13 101 13 [1,8,11,12,0,6,7,10,4,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step443098 : Forces 13 101 16 [1,8,11,0,12,6,7,10,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443099 : Forces 13 101 16 [1,8,11,15,12,6,7,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 9 27 ?_
  decide +kernel

theorem step443100 : Forces 13 101 16 [1,8,11,0,12,6,7,10,4,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step428747 : Forces 13 101 15 [1,8,11,0,12,6,7,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step443098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395228 : Forces 13 101 14 [1,8,11,0,12,6,7,10,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step428747
  decide +kernel

theorem step330656 : Forces 13 101 13 [1,8,11,0,12,6,7,10,4,0,3,2] [] Required := by
  refine advance 5 7 ?_ step395228
  decide +kernel

theorem step330657 : Forces 13 101 13 [1,8,11,0,0,6,7,10,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step235059 : Forces 13 101 12 [1,8,11,0,0,6,7,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330655⟩, step330656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330658 : Forces 13 101 13 [1,8,0,11,0,6,7,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330659 : Forces 13 101 13 [1,8,12,11,0,6,7,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step330660 : Forces 13 101 13 [1,8,0,11,12,6,7,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step330661 : Forces 13 101 13 [1,8,0,11,0,6,7,10,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step235060 : Forces 13 101 12 [1,8,0,11,0,6,7,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330659⟩, True.intro⟩, step330660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235061 : Forces 13 101 12 [1,8,0,0,11,6,7,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step235062 : Forces 13 101 12 [1,8,0,0,0,6,7,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153577 : Forces 13 101 11 [1,8,0,0,0,6,7,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step235058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235059⟩, step235060⟩, step235061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153578 : Forces 13 101 11 [1,8,0,0,0,6,7,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step90375 : Forces 13 101 10 [1,8,0,0,0,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153574⟩, step153575⟩, step153576⟩, True.intro⟩, True.intro⟩, step153577⟩, True.intro⟩, step153578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43435 : Forces 13 101 9 [1,8,0,0,0,6,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90375
  decide +kernel

theorem step90376 : Forces 13 101 10 [1,0,8,0,0,6,7,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step235063 : Forces 13 101 12 [1,9,8,0,0,6,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step330662 : Forces 13 101 13 [1,9,8,11,0,6,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330663 : Forces 13 101 13 [1,9,8,11,12,6,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step330664 : Forces 13 101 13 [1,9,8,11,0,6,7,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step330665 : Forces 13 101 13 [1,9,8,11,0,6,7,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step235064 : Forces 13 101 12 [1,9,8,11,0,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330663⟩, True.intro⟩, True.intro⟩, step330664⟩, True.intro⟩, step330665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235065 : Forces 13 101 12 [1,9,8,0,11,6,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step235066 : Forces 13 101 12 [1,9,8,0,0,6,7,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step235067 : Forces 13 101 12 [1,9,8,0,0,6,7,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153579 : Forces 13 101 11 [1,9,8,0,0,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235064⟩, step235065⟩, True.intro⟩, True.intro⟩, step235066⟩, True.intro⟩, step235067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90377 : Forces 13 101 10 [1,9,8,0,0,6,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153579
  decide +kernel

theorem step90378 : Forces 13 101 10 [1,0,8,9,0,6,7,0,4,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step153580 : Forces 13 101 11 [1,0,8,0,9,6,7,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step330666 : Forces 13 101 13 [1,10,8,0,9,6,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330667 : Forces 13 101 13 [1,10,8,12,9,6,7,0,4,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step330668 : Forces 13 101 13 [1,10,8,0,9,6,7,12,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step330669 : Forces 13 101 13 [1,10,8,0,9,6,7,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step235068 : Forces 13 101 12 [1,10,8,0,9,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330668⟩, True.intro⟩, step330669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153581 : Forces 13 101 11 [1,10,8,0,9,6,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235068
  decide +kernel

theorem step153582 : Forces 13 101 11 [1,0,8,10,9,6,7,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629264941c4a0c2105162882),(666,p 0x193149264a0e2106122082)] ?_
  decide +kernel

theorem step153583 : Forces 13 101 11 [1,0,8,0,9,6,7,10,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153584 : Forces 13 101 11 [1,0,8,0,9,6,7,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90379 : Forces 13 101 10 [1,0,8,0,9,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153581⟩, True.intro⟩, step153582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153583⟩, True.intro⟩, step153584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90380 : Forces 13 101 10 [1,0,8,0,0,6,7,9,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step90381 : Forces 13 101 10 [1,0,8,0,0,6,7,0,4,9,3,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step43436 : Forces 13 101 9 [1,0,8,0,0,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90377⟩, True.intro⟩, step90378⟩, step90379⟩, True.intro⟩, True.intro⟩, step90380⟩, True.intro⟩, step90381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90382 : Forces 13 101 10 [1,0,0,8,0,6,7,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step235069 : Forces 13 101 12 [1,9,0,8,0,6,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step330670 : Forces 13 101 13 [1,9,11,8,0,6,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330671 : Forces 13 101 13 [1,9,11,8,12,6,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step330672 : Forces 13 101 13 [1,9,11,8,0,6,7,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step330673 : Forces 13 101 13 [1,9,11,8,0,6,7,0,4,12,3,2] [] Required := by
  refine collision 0 3 8 12 21 ?_
  decide +kernel

theorem step235070 : Forces 13 101 12 [1,9,11,8,0,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330671⟩, True.intro⟩, True.intro⟩, step330672⟩, True.intro⟩, step330673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330674 : Forces 13 101 13 [1,9,0,8,11,6,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330675 : Forces 13 101 13 [1,9,12,8,11,6,7,0,4,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step330676 : Forces 13 101 13 [1,9,0,8,11,6,7,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step330677 : Forces 13 101 13 [1,9,0,8,11,6,7,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step235071 : Forces 13 101 12 [1,9,0,8,11,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330676⟩, True.intro⟩, step330677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330678 : Forces 13 101 13 [1,9,0,8,0,6,7,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330679 : Forces 13 101 13 [1,9,12,8,0,6,7,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step330680 : Forces 13 101 13 [1,9,0,8,12,6,7,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step330681 : Forces 13 101 13 [1,9,0,8,0,6,7,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step235072 : Forces 13 101 12 [1,9,0,8,0,6,7,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330679⟩, True.intro⟩, step330680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235073 : Forces 13 101 12 [1,9,0,8,0,6,7,0,4,11,3,2] [] Required := by
  refine priced 10002 [(323,p 0x32520e25061e39482c418820c2),(967,p 0x1325071e314824318818c2),(968,p 0x1321071a294824318818c2)] ?_
  decide +kernel

theorem step153585 : Forces 13 101 11 [1,9,0,8,0,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235070⟩, True.intro⟩, step235071⟩, True.intro⟩, True.intro⟩, step235072⟩, True.intro⟩, step235073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90383 : Forces 13 101 10 [1,9,0,8,0,6,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153585
  decide +kernel

theorem step90384 : Forces 13 101 10 [1,0,9,8,0,6,7,0,4,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step90385 : Forces 13 101 10 [1,0,0,8,9,6,7,0,4,0,3,2] [] Required := by
  refine priced 99 [(1,p 0x19314932620e310612828941079a3082),(10,p 0x64c52499283894185922082),(4,p 0x64c524992838841848e1882)] ?_
  decide +kernel

theorem step90386 : Forces 13 101 10 [1,0,0,8,0,6,7,9,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step90387 : Forces 13 101 10 [1,0,0,8,0,6,7,0,4,9,3,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step43437 : Forces 13 101 9 [1,0,0,8,0,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90383⟩, step90384⟩, True.intro⟩, step90385⟩, True.intro⟩, True.intro⟩, step90386⟩, True.intro⟩, step90387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90388 : Forces 13 101 10 [1,0,0,0,8,6,7,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step235074 : Forces 13 101 12 [1,9,0,0,8,6,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235075 : Forces 13 101 12 [1,9,11,0,8,6,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step330682 : Forces 13 101 13 [1,9,0,11,8,6,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330683 : Forces 13 101 13 [1,9,12,11,8,6,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step330684 : Forces 13 101 13 [1,9,0,11,8,6,7,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step330685 : Forces 13 101 13 [1,9,0,11,8,6,7,0,4,12,3,2] [] Required := by
  refine collision 4 7 8 12 21 ?_
  decide +kernel

theorem step235076 : Forces 13 101 12 [1,9,0,11,8,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330684⟩, True.intro⟩, step330685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235077 : Forces 13 101 12 [1,9,0,0,8,6,7,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f34418820c2)] ?_
  decide +kernel

theorem step235078 : Forces 13 101 12 [1,9,0,0,8,6,7,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step153586 : Forces 13 101 11 [1,9,0,0,8,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235075⟩, step235076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235077⟩, True.intro⟩, step235078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90389 : Forces 13 101 10 [1,9,0,0,8,6,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153586
  decide +kernel

theorem step153587 : Forces 13 101 11 [1,0,9,0,8,6,7,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step330686 : Forces 13 101 13 [1,10,9,0,8,6,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330687 : Forces 13 101 13 [1,10,9,12,8,6,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step330688 : Forces 13 101 13 [1,10,9,0,8,6,7,12,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step330689 : Forces 13 101 13 [1,10,9,0,8,6,7,0,4,12,3,2] [] Required := by
  refine collision 4 7 8 12 21 ?_
  decide +kernel

theorem step235079 : Forces 13 101 12 [1,10,9,0,8,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330688⟩, True.intro⟩, step330689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153588 : Forces 13 101 11 [1,10,9,0,8,6,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235079
  decide +kernel

theorem step153589 : Forces 13 101 11 [1,0,9,10,8,6,7,0,4,0,3,2] [] Required := by
  refine priced 10002 [(441,p 0x32629264941c4a0c25051a2082),(147,p 0x193149324a0e2506122082),(687,p 0x193149264a0e2106122082),(49,p 0x32629225080e1882),(147,p 0x2a529225080e1882)] ?_
  decide +kernel

theorem step153590 : Forces 13 101 11 [1,0,9,0,8,6,7,10,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step153591 : Forces 13 101 11 [1,0,9,0,8,6,7,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step90390 : Forces 13 101 10 [1,0,9,0,8,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153588⟩, True.intro⟩, step153589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153590⟩, True.intro⟩, step153591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153592 : Forces 13 101 11 [1,0,0,9,8,6,7,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a49925071283084145962882),(1,p 0x64c52499283884184922082),(1,p 0x62944c841c38e1882)] ?_
  decide +kernel

theorem step330690 : Forces 13 101 13 [1,10,0,9,8,6,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330691 : Forces 13 101 13 [1,10,12,9,8,6,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step330692 : Forces 13 101 13 [1,10,0,9,8,6,7,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step330693 : Forces 13 101 13 [1,10,0,9,8,6,7,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step235080 : Forces 13 101 12 [1,10,0,9,8,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330692⟩, True.intro⟩, step330693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153593 : Forces 13 101 11 [1,10,0,9,8,6,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235080
  decide +kernel

theorem step153594 : Forces 13 101 11 [1,0,10,9,8,6,7,0,4,0,3,2] [] Required := by
  refine priced 10002 [(441,p 0x32629264941c4a0c25051a2082),(147,p 0x193149324a0e2506122082),(687,p 0x193149264a0e2106122082),(49,p 0x32629225080e1882),(147,p 0x2a529225080e1882)] ?_
  decide +kernel

theorem step153595 : Forces 13 101 11 [1,0,0,9,8,6,7,10,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step153596 : Forces 13 101 11 [1,0,0,9,8,6,7,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step90391 : Forces 13 101 10 [1,0,0,9,8,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153593⟩, step153594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153595⟩, True.intro⟩, step153596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90392 : Forces 13 101 10 [1,0,0,0,8,6,7,9,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step90393 : Forces 13 101 10 [1,0,0,0,8,6,7,0,4,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step43438 : Forces 13 101 9 [1,0,0,0,8,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90389⟩, step90390⟩, step90391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90392⟩, True.intro⟩, step90393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43439 : Forces 13 101 9 [1,0,0,0,0,6,7,8,4,0,3,2] [] Required := by
  refine priced 10003 [(143,p 0x326292314818a38c5189a679a3082),(1000,p 0xc98a48a52089a4922082),(143,p 0x64c52479a4922082),(857,p 0x59238a1082)] ?_
  decide +kernel

theorem step43440 : Forces 13 101 9 [1,0,0,0,0,6,7,0,4,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step19388 : Forces 13 101 8 [1,0,0,0,0,6,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43435⟩, step43436⟩, step43437⟩, step43438⟩, True.intro⟩, True.intro⟩, step43439⟩, True.intro⟩, step43440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43441 : Forces 13 101 9 [1,0,0,0,0,6,0,7,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904c939889e5962882),(1,p 0x3262924c839879a4922082),(1,p 0x629444739869638e1882)] ?_
  decide +kernel

theorem step153597 : Forces 13 101 11 [1,8,0,0,0,6,0,7,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step330694 : Forces 13 101 13 [1,8,10,0,0,6,0,7,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step395229 : Forces 13 101 14 [1,8,10,12,0,6,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step395230 : Forces 13 101 14 [1,8,10,12,13,6,0,7,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step395231 : Forces 13 101 14 [1,8,10,12,0,6,13,7,4,0,3,2] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step395232 : Forces 13 101 14 [1,8,10,12,0,6,0,7,4,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step330695 : Forces 13 101 13 [1,8,10,12,0,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395230⟩, True.intro⟩, step395231⟩, True.intro⟩, True.intro⟩, step395232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330696 : Forces 13 101 13 [1,8,10,0,12,6,0,7,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step330697 : Forces 13 101 13 [1,8,10,0,0,6,12,7,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step330698 : Forces 13 101 13 [1,8,10,0,0,6,0,7,4,12,3,2] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step235081 : Forces 13 101 12 [1,8,10,0,0,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step330694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330695⟩, step330696⟩, True.intro⟩, step330697⟩, True.intro⟩, True.intro⟩, step330698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153598 : Forces 13 101 11 [1,8,10,0,0,6,0,7,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step235081
  decide +kernel

theorem step330699 : Forces 13 101 13 [1,8,0,10,0,6,0,7,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step395233 : Forces 13 101 14 [1,8,12,10,0,6,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428748 : Forces 13 101 15 [1,8,12,10,13,6,0,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428749 : Forces 13 101 15 [1,8,12,10,13,6,14,7,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step428750 : Forces 13 101 15 [1,8,12,10,13,6,0,7,4,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step395234 : Forces 13 101 14 [1,8,12,10,13,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428749⟩, True.intro⟩, True.intro⟩, step428750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395235 : Forces 13 101 14 [1,8,12,10,0,6,13,7,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step395236 : Forces 13 101 14 [1,8,12,10,0,6,0,7,4,13,3,2] [] Required := by
  refine collision 2 4 8 12 22 ?_
  decide +kernel

theorem step330700 : Forces 13 101 13 [1,8,12,10,0,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395234⟩, True.intro⟩, step395235⟩, True.intro⟩, True.intro⟩, step395236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395237 : Forces 13 101 14 [1,8,0,10,12,6,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step395238 : Forces 13 101 14 [1,8,13,10,12,6,0,7,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step428751 : Forces 13 101 15 [1,8,0,10,12,6,13,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428752 : Forces 13 101 15 [1,8,14,10,12,6,13,7,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step428753 : Forces 13 101 15 [1,8,0,10,12,6,13,7,4,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step395239 : Forces 13 101 14 [1,8,0,10,12,6,13,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395240 : Forces 13 101 14 [1,8,0,10,12,6,0,7,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step330701 : Forces 13 101 13 [1,8,0,10,12,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395239⟩, True.intro⟩, True.intro⟩, step395240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330702 : Forces 13 101 13 [1,8,0,10,0,6,12,7,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482231482c418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step330703 : Forces 13 101 13 [1,8,0,10,0,6,0,7,4,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step235082 : Forces 13 101 12 [1,8,0,10,0,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step330699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330700⟩, True.intro⟩, step330701⟩, True.intro⟩, step330702⟩, True.intro⟩, True.intro⟩, step330703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153599 : Forces 13 101 11 [1,8,0,10,0,6,0,7,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step235082
  decide +kernel

theorem step330704 : Forces 13 101 13 [1,8,0,0,10,6,0,7,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step395241 : Forces 13 101 14 [1,8,12,0,10,6,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428754 : Forces 13 101 15 [1,8,12,13,10,6,0,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428755 : Forces 13 101 15 [1,8,12,13,10,6,14,7,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step428756 : Forces 13 101 15 [1,8,12,13,10,6,0,7,4,14,3,2] [] Required := by
  refine collision 3 5 8 12 23 ?_
  decide +kernel

theorem step395242 : Forces 13 101 14 [1,8,12,13,10,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428755⟩, True.intro⟩, True.intro⟩, step428756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395243 : Forces 13 101 14 [1,8,12,0,10,6,13,7,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step395244 : Forces 13 101 14 [1,8,12,0,10,6,0,7,4,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step330705 : Forces 13 101 13 [1,8,12,0,10,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395242⟩, True.intro⟩, True.intro⟩, step395243⟩, True.intro⟩, True.intro⟩, step395244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395245 : Forces 13 101 14 [1,8,0,12,10,6,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step395246 : Forces 13 101 14 [1,8,13,12,10,6,0,7,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step428757 : Forces 13 101 15 [1,8,0,12,10,6,13,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428758 : Forces 13 101 15 [1,8,14,12,10,6,13,7,4,0,3,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step428759 : Forces 13 101 15 [1,8,0,12,10,6,13,7,4,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step395247 : Forces 13 101 14 [1,8,0,12,10,6,13,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395248 : Forces 13 101 14 [1,8,0,12,10,6,0,7,4,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step330706 : Forces 13 101 13 [1,8,0,12,10,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395247⟩, True.intro⟩, True.intro⟩, step395248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330707 : Forces 13 101 13 [1,8,0,0,10,6,12,7,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40d2c418820c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step330708 : Forces 13 101 13 [1,8,0,0,10,6,0,7,4,12,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step235083 : Forces 13 101 12 [1,8,0,0,10,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step330704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330705⟩, step330706⟩, True.intro⟩, True.intro⟩, step330707⟩, True.intro⟩, True.intro⟩, step330708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153600 : Forces 13 101 11 [1,8,0,0,10,6,0,7,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step235083
  decide +kernel

theorem step153601 : Forces 13 101 11 [1,8,0,0,0,6,10,7,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e44d2c418820c2),(3,p 0x59218c6)] ?_
  decide +kernel

theorem step153602 : Forces 13 101 11 [1,8,0,0,0,6,0,7,4,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step90394 : Forces 13 101 10 [1,8,0,0,0,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step153597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153598⟩, step153599⟩, step153600⟩, True.intro⟩, step153601⟩, True.intro⟩, True.intro⟩, step153602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43442 : Forces 13 101 9 [1,8,0,0,0,6,0,7,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90394
  decide +kernel

theorem step90395 : Forces 13 101 10 [1,0,8,0,0,6,0,7,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step330709 : Forces 13 101 13 [1,9,8,0,0,6,0,7,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step395249 : Forces 13 101 14 [1,9,8,12,0,6,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428760 : Forces 13 101 15 [1,9,8,12,13,6,0,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428761 : Forces 13 101 15 [1,9,8,12,13,6,14,7,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step428762 : Forces 13 101 15 [1,9,8,12,13,6,0,7,4,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step395250 : Forces 13 101 14 [1,9,8,12,13,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428761⟩, True.intro⟩, True.intro⟩, step428762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395251 : Forces 13 101 14 [1,9,8,12,0,6,13,7,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step395252 : Forces 13 101 14 [1,9,8,12,0,6,0,7,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step330710 : Forces 13 101 13 [1,9,8,12,0,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395250⟩, True.intro⟩, step395251⟩, True.intro⟩, True.intro⟩, step395252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330711 : Forces 13 101 13 [1,9,8,0,12,6,0,7,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step330712 : Forces 13 101 13 [1,9,8,0,0,6,12,7,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step330713 : Forces 13 101 13 [1,9,8,0,0,6,0,7,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step235084 : Forces 13 101 12 [1,9,8,0,0,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step330709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330710⟩, step330711⟩, True.intro⟩, step330712⟩, True.intro⟩, True.intro⟩, step330713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153603 : Forces 13 101 11 [1,9,8,0,0,6,0,7,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step235084
  decide +kernel

theorem step90396 : Forces 13 101 10 [1,9,8,0,0,6,0,7,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153603
  decide +kernel

theorem step90397 : Forces 13 101 10 [1,0,8,9,0,6,0,7,4,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e622394818a3162882),(741,p 0x19314918a41324e622314818a3122082),(741,p 0x1ce70a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step90398 : Forces 13 101 10 [1,0,8,0,9,6,0,7,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f1883162882),(527,p 0x19314918a41324e610728d1883122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step90399 : Forces 13 101 10 [1,0,8,0,0,6,9,7,4,0,3,2] [] Required := by
  refine priced 9998 [(735,p 0xc98a48c520528e4cf1883122082),(294,p 0x64c524629044d1483122082),(589,p 0xb10840a1082),(735,p 0x10840a1082),(588,p 0xa1082)] ?_
  decide +kernel

theorem step90400 : Forces 13 101 10 [1,0,8,0,0,6,0,7,4,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step43443 : Forces 13 101 9 [1,0,8,0,0,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step90395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90396⟩, True.intro⟩, step90397⟩, step90398⟩, True.intro⟩, step90399⟩, True.intro⟩, True.intro⟩, step90400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90401 : Forces 13 101 10 [1,0,0,8,0,6,0,7,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step330714 : Forces 13 101 13 [1,9,0,8,0,6,0,7,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step395253 : Forces 13 101 14 [1,9,12,8,0,6,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step395254 : Forces 13 101 14 [1,9,12,8,13,6,0,7,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step395255 : Forces 13 101 14 [1,9,12,8,0,6,13,7,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step395256 : Forces 13 101 14 [1,9,12,8,0,6,0,7,4,13,3,2] [] Required := by
  refine collision 0 3 8 12 22 ?_
  decide +kernel

theorem step330715 : Forces 13 101 13 [1,9,12,8,0,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395254⟩, True.intro⟩, step395255⟩, True.intro⟩, True.intro⟩, step395256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395257 : Forces 13 101 14 [1,9,0,8,12,6,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428763 : Forces 13 101 15 [1,9,13,8,12,6,0,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428764 : Forces 13 101 15 [1,9,13,8,12,6,14,7,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step428765 : Forces 13 101 15 [1,9,13,8,12,6,0,7,4,14,3,2] [] Required := by
  refine collision 0 3 8 12 23 ?_
  decide +kernel

theorem step395258 : Forces 13 101 14 [1,9,13,8,12,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428764⟩, True.intro⟩, True.intro⟩, step428765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395259 : Forces 13 101 14 [1,9,0,8,12,6,13,7,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step395260 : Forces 13 101 14 [1,9,0,8,12,6,0,7,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step330716 : Forces 13 101 13 [1,9,0,8,12,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395259⟩, True.intro⟩, True.intro⟩, step395260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395261 : Forces 13 101 14 [1,9,0,8,0,6,12,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step395262 : Forces 13 101 14 [1,9,13,8,0,6,12,7,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step395263 : Forces 13 101 14 [1,9,0,8,13,6,12,7,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step395264 : Forces 13 101 14 [1,9,0,8,0,6,12,7,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step330717 : Forces 13 101 13 [1,9,0,8,0,6,12,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395262⟩, True.intro⟩, step395263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330718 : Forces 13 101 13 [1,9,0,8,0,6,0,7,4,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step235085 : Forces 13 101 12 [1,9,0,8,0,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step330714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330715⟩, True.intro⟩, step330716⟩, True.intro⟩, step330717⟩, True.intro⟩, True.intro⟩, step330718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153604 : Forces 13 101 11 [1,9,0,8,0,6,0,7,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step235085
  decide +kernel

theorem step90402 : Forces 13 101 10 [1,9,0,8,0,6,0,7,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153604
  decide +kernel

theorem step90403 : Forces 13 101 10 [1,0,9,8,0,6,0,7,4,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e622394818a3162882),(741,p 0x19314918a41324e622314818a3122082),(741,p 0x1ce70a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step90404 : Forces 13 101 10 [1,0,0,8,9,6,0,7,4,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step90405 : Forces 13 101 10 [1,0,0,8,0,6,9,7,4,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x19314918a40c51c628c4c929079a3082),(435,p 0x64c5245a903c62905922082),(1304,p 0x38a1082)] ?_
  decide +kernel

theorem step90406 : Forces 13 101 10 [1,0,0,8,0,6,0,7,4,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step43444 : Forces 13 101 9 [1,0,0,8,0,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step90401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90402⟩, step90403⟩, True.intro⟩, step90404⟩, True.intro⟩, step90405⟩, True.intro⟩, True.intro⟩, step90406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43445 : Forces 13 101 9 [1,0,0,0,8,6,0,7,4,0,3,2] [] Required := by
  refine priced 9999 [(444,p 0x32629231482649cc24e51e6962882),(223,p 0x32629231482649cc24e51a6922082),(222,p 0x32629231482649cc20e51a6922082),(222,p 0x32629231482649cc20e51a5922082),(445,p 0x38a1082)] ?_
  decide +kernel

theorem step43446 : Forces 13 101 9 [1,0,0,0,0,6,8,7,4,0,3,2] [] Required := by
  refine priced 10003 [(143,p 0x326292314818a38c5189a679a3082),(1000,p 0xc98a48a52089a4922082),(143,p 0x64c52479a4922082),(857,p 0x59238a1082)] ?_
  decide +kernel

theorem step43447 : Forces 13 101 9 [1,0,0,0,0,6,0,7,4,8,3,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step19389 : Forces 13 101 8 [1,0,0,0,0,6,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step43441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43442⟩, step43443⟩, step43444⟩, step43445⟩, True.intro⟩, step43446⟩, True.intro⟩, True.intro⟩, step43447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19390 : Forces 13 101 8 [1,0,0,0,0,6,0,0,4,7,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1954939889e6922082),(119,p 0x134c839879a4922082),(238,p 0x1344739879a48e1882),(1429,p 0x1344739869638e1882),(238,p 0x133c739869638a1082)] ?_
  decide +kernel

theorem step19391 : Forces 13 101 8 [1,0,0,0,0,0,6,0,4,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

end Pure13L101
