import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22455 : Forces 14 118 10 [3,1,0,0,0,6,8,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step22456 : Forces 14 118 10 [3,1,9,0,0,6,8,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0xdb6aaa4a0e21061e68841842082102),(1428,p 0x1755321081a2108)] ?_
  decide +kernel

theorem step42254 : Forces 14 118 11 [3,1,0,9,0,6,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step42255 : Forces 14 118 11 [3,1,10,9,0,6,8,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step42256 : Forces 14 118 11 [3,1,0,9,10,6,8,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(222,p 0x6db6d72907128309414420834618830c2),(445,p 0x6db6d72907128309414420834618828c2),(222,p 0x6db6d52507128308414420834618828c2)] ?_
  decide +kernel

theorem step42257 : Forces 14 118 11 [3,1,0,9,0,6,8,10,0,0,0,5,2] [] Required := by
  refine priced 10002 [(102,p 0x6db6cd4a05a4e29262649483c718830c2),(510,p 0x6db5ca4a04a4e252622394824418820c2),(715,p 0x36daa525025271e314824418820c2),(204,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step80751 : Forces 14 118 12 [3,1,0,9,0,6,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step80752 : Forces 14 118 12 [3,1,11,9,0,6,8,0,10,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x36b94a49321071a2948),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step80753 : Forces 14 118 12 [3,1,0,9,11,6,8,0,10,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa4972907128309414420834618830c2),(313,p 0x1b6cd524b948389418420a34518828c2),(313,p 0x1b6cd524a948389418420a34518828c2),(312,p 0xb5ac4210)] ?_
  decide +kernel

theorem step80754 : Forces 14 118 12 [3,1,0,9,0,6,8,11,10,0,0,5,2] [] Required := by
  refine priced 10002 [(111,p 0x36d9aa48c520528e294626414834618830c2),(556,p 0xdb65a92294822394824418820c2),(666,p 0xdb6529229481e314824418820c2),(223,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step128830 : Forces 14 118 13 [3,1,0,9,0,6,8,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128831 : Forces 14 118 13 [3,1,12,9,0,6,8,0,10,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step128832 : Forces 14 118 13 [3,1,0,9,12,6,8,0,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step128833 : Forces 14 118 13 [3,1,0,9,0,6,8,12,10,11,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad22d6826414834618830c2),(476,p 0x366ad42d691e394824418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step128834 : Forces 14 118 13 [3,1,0,9,0,6,8,0,10,11,12,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80755 : Forces 14 118 12 [3,1,0,9,0,6,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step128830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128831⟩, True.intro⟩, step128832⟩, True.intro⟩, True.intro⟩, step128833⟩, True.intro⟩, True.intro⟩, step128834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80756 : Forces 14 118 12 [3,1,0,9,0,6,8,0,10,0,11,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1b2d492a4a0e250622394824418820c2),(555,p 0x1b2d49264a0e21061e394824418820c2),(556,p 0x1b2949264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step42258 : Forces 14 118 11 [3,1,0,9,0,6,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step80751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80752⟩, True.intro⟩, step80753⟩, True.intro⟩, True.intro⟩, step80754⟩, True.intro⟩, step80755⟩, step80756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42259 : Forces 14 118 11 [3,1,0,9,0,6,8,0,0,10,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8daa520e250622394834618828c2),(445,p 0x6cd5a8daa520e25062239482c518820c2),(666,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step42260 : Forces 14 118 11 [3,1,0,9,0,6,8,0,0,0,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x36ba64a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step22457 : Forces 14 118 10 [3,1,0,9,0,6,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42255⟩, True.intro⟩, step42256⟩, True.intro⟩, True.intro⟩, step42257⟩, step42258⟩, step42259⟩, step42260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42261 : Forces 14 118 11 [3,1,0,0,9,6,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step42262 : Forces 14 118 11 [3,1,10,0,9,6,8,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step42263 : Forces 14 118 11 [3,1,0,10,9,6,8,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(222,p 0x6db6d72907128309414420834618830c2),(445,p 0x6db6d72907128309414420834618828c2),(222,p 0x6db6d52507128308414420834618828c2)] ?_
  decide +kernel

theorem step42264 : Forces 14 118 11 [3,1,0,0,9,6,8,10,0,0,0,5,2] [] Required := by
  refine priced 9998 [(112,p 0x6db6cc4a0524e29261292913c718830c2),(113,p 0x6db6cc4a0524e292612929134618830c2),(112,p 0x6db6cb4a0524e292612929134618830c2),(337,p 0x36dae5250252712930f2c518820c2),(1011,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step80757 : Forces 14 118 12 [3,1,0,0,9,6,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step80758 : Forces 14 118 12 [3,1,11,0,9,6,8,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80759 : Forces 14 118 12 [3,1,0,11,9,6,8,0,10,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa4972907128309414420834618830c2),(313,p 0x1b6cd524b948389418420a34518828c2),(313,p 0x1b6cd524a948389418420a34518828c2),(312,p 0xb5ac4210)] ?_
  decide +kernel

theorem step80760 : Forces 14 118 12 [3,1,0,0,9,6,8,11,10,0,0,5,2] [] Required := by
  refine priced 10004 [(179,p 0x1b6cd5246290294714a3113c718830c2),(178,p 0x1b6cd5246290294714a31134618830c2),(179,p 0x1b6cd5245a90294714a31134618830c2),(1071,p 0x36b94a48b1c318818c2)] ?_
  decide +kernel

theorem step128835 : Forces 14 118 13 [3,1,0,0,9,6,8,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step128836 : Forces 14 118 13 [3,1,12,0,9,6,8,0,10,11,0,5,2] [] Required := by
  refine priced 10002 [(811,p 0x1b356a1ab497290712830941478c41862082902),(270,p 0xd96b5084202108),(811,p 0xb5ac4210)] ?_
  decide +kernel

theorem step128837 : Forces 14 118 13 [3,1,0,12,9,6,8,0,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step128838 : Forces 14 118 13 [3,1,0,0,9,6,8,12,10,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step128839 : Forces 14 118 13 [3,1,0,0,9,6,8,0,10,11,12,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step80761 : Forces 14 118 12 [3,1,0,0,9,6,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step128835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128836⟩, step128837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128838⟩, True.intro⟩, True.intro⟩, step128839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80762 : Forces 14 118 12 [3,1,0,0,9,6,8,0,10,0,11,5,2] [] Required := by
  refine priced 9999 [(357,p 0x1b35492a520e250612828f34618828c2),(357,p 0x1b35492a4a0e250610828f2c518820c2),(357,p 0xb94a493210710830d1c318818c2),(715,p 0x5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step42265 : Forces 14 118 11 [3,1,0,0,9,6,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step80757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80758⟩, step80759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80760⟩, True.intro⟩, step80761⟩, step80762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80763 : Forces 14 118 12 [3,1,0,0,9,6,8,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step80764 : Forces 14 118 12 [3,1,11,0,9,6,8,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80765 : Forces 14 118 12 [3,1,0,11,9,6,8,0,0,10,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x366ad46d72907148309414420834618830c2),(1,p 0x1b356a36a928389418420a34618830c2),(1,p 0x1b356a36a928389418420a2c518820c2),(2,p 0xd9ab5154c841c420c1c318818c2)] ?_
  decide +kernel

theorem step80766 : Forces 14 118 12 [3,1,0,0,9,6,8,11,0,10,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cb4a0524e292612929134618830c2),(416,p 0xd9ab515292812938d24418820c2),(834,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step128840 : Forces 14 118 13 [3,1,0,0,9,6,8,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step128841 : Forces 14 118 13 [3,1,12,0,9,6,8,0,11,10,0,5,2] [] Required := by
  refine priced 10002 [(811,p 0x1b356a1ab497290712830941478c41862082902),(270,p 0xd96b5084202108),(811,p 0xb5ac4210)] ?_
  decide +kernel

theorem step128842 : Forces 14 118 13 [3,1,0,12,9,6,8,0,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step128843 : Forces 14 118 13 [3,1,0,0,9,6,8,12,11,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step128844 : Forces 14 118 13 [3,1,0,0,9,6,8,0,11,10,12,5,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e250610828f2c518820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step80767 : Forces 14 118 12 [3,1,0,0,9,6,8,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step128840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128841⟩, step128842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128843⟩, True.intro⟩, True.intro⟩, step128844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80768 : Forces 14 118 12 [3,1,0,0,9,6,8,0,0,10,11,5,2] [] Required := by
  refine priced 5001 [(139,p 0xdaa4a0e210610828f34618830c2),(972,p 0x553210710830d1c318818c2),(139,p 0x990840b1c318818c2)] ?_
  decide +kernel

theorem step42266 : Forces 14 118 11 [3,1,0,0,9,6,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step80763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80764⟩, step80765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80766⟩, step80767⟩, True.intro⟩, step80768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42267 : Forces 14 118 11 [3,1,0,0,9,6,8,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step22458 : Forces 14 118 10 [3,1,0,0,9,6,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42262⟩, step42263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42264⟩, step42265⟩, step42266⟩, step42267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22459 : Forces 14 118 10 [3,1,0,0,0,6,8,9,0,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step42268 : Forces 14 118 11 [3,1,0,0,0,6,8,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step42269 : Forces 14 118 11 [3,1,10,0,0,6,8,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step80769 : Forces 14 118 12 [3,1,0,10,0,6,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step80770 : Forces 14 118 12 [3,1,11,10,0,6,8,0,9,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x36b94a49321071a2948),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step80771 : Forces 14 118 12 [3,1,0,10,11,6,8,0,9,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834618830c2),(1,p 0x1b6cd524a948389418420a2c518820c2)] ?_
  decide +kernel

theorem step80772 : Forces 14 118 12 [3,1,0,10,0,6,8,11,9,0,0,5,2] [] Required := by
  refine priced 10002 [(111,p 0x36d9aa48c520528e294626414834618830c2),(556,p 0xdb65a92294822394824418820c2),(666,p 0xdb6529229481e314824418820c2),(223,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step128845 : Forces 14 118 13 [3,1,0,10,0,6,8,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128846 : Forces 14 118 13 [3,1,12,10,0,6,8,0,9,11,0,5,2] [] Required := by
  refine priced 10000 [(230,p 0x1b356a1ab49529071483111ca40c51862883142),(115,p 0x1b356a1ab495250712830f1ca40c51862882942),(1149,p 0x1b356a2a4a0e21061e3148)] ?_
  decide +kernel

theorem step128847 : Forces 14 118 13 [3,1,0,10,12,6,8,0,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step128848 : Forces 14 118 13 [3,1,0,10,0,6,8,12,9,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step128849 : Forces 14 118 13 [3,1,0,10,0,6,8,0,9,11,12,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80773 : Forces 14 118 12 [3,1,0,10,0,6,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step128845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128846⟩, True.intro⟩, step128847⟩, True.intro⟩, True.intro⟩, step128848⟩, True.intro⟩, True.intro⟩, step128849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128850 : Forces 14 118 13 [3,1,0,10,0,6,8,0,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128851 : Forces 14 118 13 [3,1,12,10,0,6,8,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step128852 : Forces 14 118 13 [3,1,0,10,12,6,8,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step128853 : Forces 14 118 13 [3,1,0,10,0,6,8,12,9,0,11,5,2] [] Required := by
  refine priced 10002 [(556,p 0x365a92294822394824418820c2),(555,p 0x365a9229481e394824418820c2),(556,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step128854 : Forces 14 118 13 [3,1,0,10,0,6,8,0,9,12,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80774 : Forces 14 118 12 [3,1,0,10,0,6,8,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step128850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128851⟩, True.intro⟩, step128852⟩, True.intro⟩, True.intro⟩, step128853⟩, True.intro⟩, step128854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42270 : Forces 14 118 11 [3,1,0,10,0,6,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step80769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80770⟩, True.intro⟩, step80771⟩, True.intro⟩, True.intro⟩, step80772⟩, True.intro⟩, step80773⟩, step80774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80775 : Forces 14 118 12 [3,1,0,0,10,6,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step80776 : Forces 14 118 12 [3,1,11,0,10,6,8,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa497290714830941478c41862083102),(357,p 0x36d9aa495290712830941478c41862082902),(1072,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step80777 : Forces 14 118 12 [3,1,0,11,10,6,8,0,9,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834618830c2),(1,p 0x1b6cd524a948389418420a2c518820c2)] ?_
  decide +kernel

theorem step80778 : Forces 14 118 12 [3,1,0,0,10,6,8,11,9,0,0,5,2] [] Required := by
  refine priced 10004 [(179,p 0x1b6cd5246290294714a3113c718830c2),(178,p 0x1b6cd5246290294714a31134618830c2),(179,p 0x1b6cd5245a90294714a31134618830c2),(1071,p 0x36b94a48b1c318818c2)] ?_
  decide +kernel

theorem step128855 : Forces 14 118 13 [3,1,0,0,10,6,8,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step128856 : Forces 14 118 13 [3,1,12,0,10,6,8,0,9,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128857 : Forces 14 118 13 [3,1,0,12,10,6,8,0,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step128858 : Forces 14 118 13 [3,1,0,0,10,6,8,12,9,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step128859 : Forces 14 118 13 [3,1,0,0,10,6,8,0,9,11,12,5,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e250610828f2c518820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step80779 : Forces 14 118 12 [3,1,0,0,10,6,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step128855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128856⟩, step128857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128858⟩, True.intro⟩, True.intro⟩, step128859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80780 : Forces 14 118 12 [3,1,0,0,10,6,8,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step42271 : Forces 14 118 11 [3,1,0,0,10,6,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step80775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80776⟩, step80777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80778⟩, True.intro⟩, step80779⟩, step80780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42272 : Forces 14 118 11 [3,1,0,0,0,6,8,10,9,0,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x1b6cb524529044d24418820c2),(834,p 0x1b64a524529044d24418820c2)] ?_
  decide +kernel

theorem step80781 : Forces 14 118 12 [3,1,0,0,0,6,8,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step80782 : Forces 14 118 12 [3,1,11,0,0,6,8,0,9,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step80783 : Forces 14 118 12 [3,1,0,11,0,6,8,0,9,10,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x366ad435692a520e290622394834618828c2),(312,p 0x366ad435692a520e25062239482c518828c2),(312,p 0x366ad42d692a4a0e25061e314824418820c2),(313,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step128860 : Forces 14 118 13 [3,1,0,0,11,6,8,0,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step128861 : Forces 14 118 13 [3,1,12,0,11,6,8,0,9,10,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x1b356a1ab495290712830941478c41862083102),(715,p 0x18b5884202108),(2142,p 0xb5ac4210)] ?_
  decide +kernel

theorem step128862 : Forces 14 118 13 [3,1,0,12,11,6,8,0,9,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step128863 : Forces 14 118 13 [3,1,0,0,11,6,8,12,9,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step128864 : Forces 14 118 13 [3,1,0,0,11,6,8,0,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step80784 : Forces 14 118 12 [3,1,0,0,11,6,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step128860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128861⟩, step128862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128863⟩, True.intro⟩, True.intro⟩, step128864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80785 : Forces 14 118 12 [3,1,0,0,0,6,8,11,9,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step80786 : Forces 14 118 12 [3,1,0,0,0,6,8,0,9,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step42273 : Forces 14 118 11 [3,1,0,0,0,6,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step80781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80782⟩, step80783⟩, step80784⟩, True.intro⟩, True.intro⟩, step80785⟩, True.intro⟩, True.intro⟩, step80786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80787 : Forces 14 118 12 [3,1,0,0,0,6,8,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step80788 : Forces 14 118 12 [3,1,11,0,0,6,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step128865 : Forces 14 118 13 [3,1,0,11,0,6,8,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128866 : Forces 14 118 13 [3,1,12,11,0,6,8,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(769,p 0x366a9254941c4a0c3c72902946),(1539,p 0x2a52924c841c314a),(1538,p 0x294a)] ?_
  decide +kernel

theorem step158618 : Forces 14 118 14 [3,1,0,11,12,6,8,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step158619 : Forces 14 118 14 [3,1,13,11,12,6,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step184644 : Forces 14 118 17 [3,1,0,11,12,6,8,13,9,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184645 : Forces 14 118 17 [3,1,16,11,12,6,8,13,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step184646 : Forces 14 118 17 [3,1,0,11,12,6,8,13,9,16,10,5,2] [] Required := by
  refine collision 4 7 9 11 26 ?_
  decide +kernel

theorem step180294 : Forces 14 118 16 [3,1,0,11,12,6,8,13,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step184644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172653 : Forces 14 118 15 [3,1,0,11,12,6,8,13,9,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step180294
  decide +kernel

theorem step158620 : Forces 14 118 14 [3,1,0,11,12,6,8,13,9,0,10,5,2] [] Required := by
  refine advance 5 7 ?_ step172653
  decide +kernel

theorem step158621 : Forces 14 118 14 [3,1,0,11,12,6,8,0,9,13,10,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step128867 : Forces 14 118 13 [3,1,0,11,12,6,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step158618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158620⟩, True.intro⟩, step158621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128868 : Forces 14 118 13 [3,1,0,11,0,6,8,12,9,0,10,5,2] [] Required := by
  refine priced 10002 [(833,p 0x365a92294822394824418820c2),(834,p 0x1b29491e314824418820c2)] ?_
  decide +kernel

theorem step128869 : Forces 14 118 13 [3,1,0,11,0,6,8,0,9,12,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80789 : Forces 14 118 12 [3,1,0,11,0,6,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step128865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128866⟩, True.intro⟩, step128867⟩, True.intro⟩, True.intro⟩, step128868⟩, True.intro⟩, step128869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80790 : Forces 14 118 12 [3,1,0,0,11,6,8,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step80791 : Forces 14 118 12 [3,1,0,0,0,6,8,11,9,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cc524529044f24418820c2),(1,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step80792 : Forces 14 118 12 [3,1,0,0,0,6,8,0,9,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step42274 : Forces 14 118 11 [3,1,0,0,0,6,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step80787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80788⟩, step80789⟩, step80790⟩, True.intro⟩, True.intro⟩, step80791⟩, True.intro⟩, step80792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22460 : Forces 14 118 10 [3,1,0,0,0,6,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step42268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42269⟩, step42270⟩, step42271⟩, True.intro⟩, True.intro⟩, step42272⟩, True.intro⟩, step42273⟩, step42274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42275 : Forces 14 118 11 [3,1,0,0,0,6,8,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step42276 : Forces 14 118 11 [3,1,10,0,0,6,8,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step42277 : Forces 14 118 11 [3,1,0,10,0,6,8,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8daa520e250622394834618828c2),(445,p 0x6cd5a8daa520e25062239482c518820c2),(666,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80793 : Forces 14 118 12 [3,1,0,0,10,6,8,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step80794 : Forces 14 118 12 [3,1,11,0,10,6,8,0,0,9,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad46d7290712830841478c41862082902),(476,p 0x366ad45d5250710830841468a41852082902),(1905,p 0x2d6b264210)] ?_
  decide +kernel

theorem step80795 : Forces 14 118 12 [3,1,0,11,10,6,8,0,0,9,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x366ad46d72907148309414420834618830c2),(1,p 0x1b356a36a928389418420a34618830c2),(1,p 0x1b356a36a928389418420a2c518820c2),(2,p 0xd9ab5154c841c420c1c318818c2)] ?_
  decide +kernel

theorem step128870 : Forces 14 118 13 [3,1,0,0,10,6,8,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128871 : Forces 14 118 13 [3,1,12,0,10,6,8,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128872 : Forces 14 118 13 [3,1,0,12,10,6,8,11,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step128873 : Forces 14 118 13 [3,1,0,0,10,6,8,11,12,9,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad2356816b3913c718830c2),(1,p 0xd96b50b1c318818c2),(1,p 0x1ab58b1c318818c2)] ?_
  decide +kernel

theorem step128874 : Forces 14 118 13 [3,1,0,0,10,6,8,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80796 : Forces 14 118 12 [3,1,0,0,10,6,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step128870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128871⟩, step128872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128873⟩, True.intro⟩, step128874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128875 : Forces 14 118 13 [3,1,0,0,10,6,8,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step128876 : Forces 14 118 13 [3,1,12,0,10,6,8,0,11,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128877 : Forces 14 118 13 [3,1,0,12,10,6,8,0,11,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step128878 : Forces 14 118 13 [3,1,0,0,10,6,8,12,11,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step128879 : Forces 14 118 13 [3,1,0,0,10,6,8,0,11,9,12,5,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e250610828f2c518820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step80797 : Forces 14 118 12 [3,1,0,0,10,6,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step128875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128876⟩, step128877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128878⟩, True.intro⟩, True.intro⟩, step128879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80798 : Forces 14 118 12 [3,1,0,0,10,6,8,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step42278 : Forces 14 118 11 [3,1,0,0,10,6,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step80793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80794⟩, step80795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80796⟩, step80797⟩, True.intro⟩, step80798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42279 : Forces 14 118 11 [3,1,0,0,0,6,8,10,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step80799 : Forces 14 118 12 [3,1,0,0,0,6,8,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step80800 : Forces 14 118 12 [3,1,11,0,0,6,8,0,10,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step80801 : Forces 14 118 12 [3,1,0,11,0,6,8,0,10,9,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x366ad435692a520e290622394834618828c2),(312,p 0x366ad435692a520e25062239482c518828c2),(312,p 0x366ad42d692a4a0e25061e314824418820c2),(313,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step128880 : Forces 14 118 13 [3,1,0,0,11,6,8,0,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step128881 : Forces 14 118 13 [3,1,12,0,11,6,8,0,10,9,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x1b356a1ab495290712830941478c41862083102),(715,p 0x18b5884202108),(2142,p 0xb5ac4210)] ?_
  decide +kernel

theorem step128882 : Forces 14 118 13 [3,1,0,12,11,6,8,0,10,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step128883 : Forces 14 118 13 [3,1,0,0,11,6,8,12,10,9,0,5,2] [] Required := by
  refine priced 5002 [(435,p 0x366ad4356916b40f34518828c2),(217,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step128884 : Forces 14 118 13 [3,1,0,0,11,6,8,0,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step80802 : Forces 14 118 12 [3,1,0,0,11,6,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step128880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128881⟩, step128882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128883⟩, True.intro⟩, True.intro⟩, step128884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80803 : Forces 14 118 12 [3,1,0,0,0,6,8,11,10,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step80804 : Forces 14 118 12 [3,1,0,0,0,6,8,0,10,9,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step42280 : Forces 14 118 11 [3,1,0,0,0,6,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step80799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80800⟩, step80801⟩, step80802⟩, True.intro⟩, True.intro⟩, step80803⟩, True.intro⟩, True.intro⟩, step80804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42281 : Forces 14 118 11 [3,1,0,0,0,6,8,0,0,9,10,5,2] [] Required := by
  refine priced 9999 [(333,p 0x1b5ca41c4a0c44f24418820c2),(1000,p 0x174c841c420c3cd24418820c2),(667,p 0x154c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step22461 : Forces 14 118 10 [3,1,0,0,0,6,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step42275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42276⟩, step42277⟩, step42278⟩, True.intro⟩, True.intro⟩, step42279⟩, step42280⟩, True.intro⟩, step42281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22462 : Forces 14 118 10 [3,1,0,0,0,6,8,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step12135 : Forces 14 118 9 [3,1,0,0,0,6,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22456⟩, step22457⟩, step22458⟩, True.intro⟩, True.intro⟩, step22459⟩, step22460⟩, step22461⟩, step22462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22463 : Forces 14 118 10 [3,1,0,0,0,6,0,8,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step22464 : Forces 14 118 10 [3,1,9,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xbaa4a521ce7162108)] ?_
  decide +kernel

end Pure14L118
