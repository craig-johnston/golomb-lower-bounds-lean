import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40641 : Forces 13 101 9 [1,0,0,0,0,5,7,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step145357 : Forces 13 101 11 [1,8,0,0,0,5,7,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step224218 : Forces 13 101 12 [1,8,10,0,0,5,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step386748 : Forces 13 101 14 [1,8,10,11,0,5,7,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step386749 : Forces 13 101 14 [1,8,10,11,13,5,7,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step423585 : Forces 13 101 15 [1,8,10,11,0,5,7,13,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step423586 : Forces 13 101 15 [1,8,10,11,14,5,7,13,3,0,4,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step423587 : Forces 13 101 15 [1,8,10,11,0,5,7,13,3,14,4,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step386750 : Forces 13 101 14 [1,8,10,11,0,5,7,13,3,0,4,2] [] Required := by
  refine splitGap ?_ step423585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386751 : Forces 13 101 14 [1,8,10,11,0,5,7,0,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317650 : Forces 13 101 13 [1,8,10,11,0,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386749⟩, True.intro⟩, True.intro⟩, step386750⟩, True.intro⟩, step386751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224219 : Forces 13 101 12 [1,8,10,11,0,5,7,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317650
  decide +kernel

theorem step386752 : Forces 13 101 14 [1,8,10,0,11,5,7,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386753 : Forces 13 101 14 [1,8,10,13,11,5,7,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step386754 : Forces 13 101 14 [1,8,10,0,11,5,7,13,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386755 : Forces 13 101 14 [1,8,10,0,11,5,7,0,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317651 : Forces 13 101 13 [1,8,10,0,11,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386754⟩, True.intro⟩, step386755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224220 : Forces 13 101 12 [1,8,10,0,11,5,7,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317651
  decide +kernel

theorem step224221 : Forces 13 101 12 [1,8,10,0,0,5,7,11,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step224222 : Forces 13 101 12 [1,8,10,0,0,5,7,0,3,11,4,2] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step145358 : Forces 13 101 11 [1,8,10,0,0,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224219⟩, step224220⟩, True.intro⟩, True.intro⟩, step224221⟩, True.intro⟩, step224222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224223 : Forces 13 101 12 [1,8,0,10,0,5,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step386756 : Forces 13 101 14 [1,8,11,10,0,5,7,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step386757 : Forces 13 101 14 [1,8,11,10,13,5,7,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step386758 : Forces 13 101 14 [1,8,11,10,0,5,7,13,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step386759 : Forces 13 101 14 [1,8,11,10,0,5,7,0,3,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step317652 : Forces 13 101 13 [1,8,11,10,0,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386757⟩, True.intro⟩, True.intro⟩, step386758⟩, True.intro⟩, step386759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224224 : Forces 13 101 12 [1,8,11,10,0,5,7,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317652
  decide +kernel

theorem step386760 : Forces 13 101 14 [1,8,0,10,11,5,7,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386761 : Forces 13 101 14 [1,8,13,10,11,5,7,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step386762 : Forces 13 101 14 [1,8,0,10,11,5,7,13,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386763 : Forces 13 101 14 [1,8,0,10,11,5,7,0,3,13,4,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step317653 : Forces 13 101 13 [1,8,0,10,11,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386762⟩, True.intro⟩, step386763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224225 : Forces 13 101 12 [1,8,0,10,11,5,7,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317653
  decide +kernel

theorem step224226 : Forces 13 101 12 [1,8,0,10,0,5,7,11,3,0,4,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a48c520628e31462649483c718838c2),(513,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step224227 : Forces 13 101 12 [1,8,0,10,0,5,7,0,3,11,4,2] [] Required := by
  refine priced 10000 [(455,p 0x2a4a0e25061e314824418820c2),(909,p 0x264a0e21061e314824418820c2),(454,p 0x264a0e21061e314824318818c2)] ?_
  decide +kernel

theorem step145359 : Forces 13 101 11 [1,8,0,10,0,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224224⟩, True.intro⟩, step224225⟩, True.intro⟩, True.intro⟩, step224226⟩, True.intro⟩, step224227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224228 : Forces 13 101 12 [1,8,0,0,10,5,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386764 : Forces 13 101 14 [1,8,11,0,10,5,7,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423588 : Forces 13 101 15 [1,8,11,13,10,5,7,0,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step423589 : Forces 13 101 15 [1,8,11,13,10,5,7,14,3,0,4,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step423590 : Forces 13 101 15 [1,8,11,13,10,5,7,0,3,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step386765 : Forces 13 101 14 [1,8,11,13,10,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step423588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423589⟩, True.intro⟩, step423590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386766 : Forces 13 101 14 [1,8,11,0,10,5,7,13,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step386767 : Forces 13 101 14 [1,8,11,0,10,5,7,0,3,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step317654 : Forces 13 101 13 [1,8,11,0,10,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386766⟩, True.intro⟩, step386767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224229 : Forces 13 101 12 [1,8,11,0,10,5,7,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317654
  decide +kernel

theorem step386768 : Forces 13 101 14 [1,8,0,11,10,5,7,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386769 : Forces 13 101 14 [1,8,13,11,10,5,7,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step386770 : Forces 13 101 14 [1,8,0,11,10,5,7,13,3,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step386771 : Forces 13 101 14 [1,8,0,11,10,5,7,0,3,13,4,2] [] Required := by
  refine collision 4 7 8 12 22 ?_
  decide +kernel

theorem step317655 : Forces 13 101 13 [1,8,0,11,10,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386770⟩, True.intro⟩, step386771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224230 : Forces 13 101 12 [1,8,0,11,10,5,7,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317655
  decide +kernel

theorem step224231 : Forces 13 101 12 [1,8,0,0,10,5,7,11,3,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520628e314614a2933c618830c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step224232 : Forces 13 101 12 [1,8,0,0,10,5,7,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step145360 : Forces 13 101 11 [1,8,0,0,10,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224229⟩, step224230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224231⟩, True.intro⟩, step224232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145361 : Forces 13 101 11 [1,8,0,0,0,5,7,10,3,0,4,2] [] Required := by
  refine priced 10001 [(357,p 0xc98a48c5205a8e4cf2c418820c2),(714,p 0x3262923cd24418820c2),(358,p 0x325a923cb24318818c2),(1785,p 0x59218c6)] ?_
  decide +kernel

theorem step145362 : Forces 13 101 11 [1,8,0,0,0,5,7,0,3,10,4,2] [] Required := by
  refine priced 10 [(1,p 0x54941c4a0c3cd24418820c2),(1,p 0x26420e3cb24318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step84332 : Forces 13 101 10 [1,8,0,0,0,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145358⟩, step145359⟩, step145360⟩, True.intro⟩, True.intro⟩, step145361⟩, True.intro⟩, step145362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40642 : Forces 13 101 9 [1,8,0,0,0,5,7,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84332
  decide +kernel

theorem step84333 : Forces 13 101 10 [1,0,8,0,0,5,7,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step224233 : Forces 13 101 12 [1,9,8,0,0,5,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step224234 : Forces 13 101 12 [1,9,8,11,0,5,7,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step386772 : Forces 13 101 14 [1,9,8,0,11,5,7,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423591 : Forces 13 101 15 [1,9,8,13,11,5,7,0,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step423592 : Forces 13 101 15 [1,9,8,13,11,5,7,14,3,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step423593 : Forces 13 101 15 [1,9,8,13,11,5,7,0,3,14,4,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step386773 : Forces 13 101 14 [1,9,8,13,11,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step423591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423592⟩, True.intro⟩, step423593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386774 : Forces 13 101 14 [1,9,8,0,11,5,7,13,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386775 : Forces 13 101 14 [1,9,8,0,11,5,7,0,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317656 : Forces 13 101 13 [1,9,8,0,11,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386774⟩, True.intro⟩, step386775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224235 : Forces 13 101 12 [1,9,8,0,11,5,7,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317656
  decide +kernel

theorem step224236 : Forces 13 101 12 [1,9,8,0,0,5,7,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step224237 : Forces 13 101 12 [1,9,8,0,0,5,7,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145363 : Forces 13 101 11 [1,9,8,0,0,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224234⟩, step224235⟩, True.intro⟩, True.intro⟩, step224236⟩, True.intro⟩, step224237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84334 : Forces 13 101 10 [1,9,8,0,0,5,7,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145363
  decide +kernel

theorem step84335 : Forces 13 101 10 [1,0,8,9,0,5,7,0,3,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0x1931492a4a0e25061e394818a3162882),(882,p 0x1931492a4a0e25061e314814a3122082),(295,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step145364 : Forces 13 101 11 [1,0,8,0,9,5,7,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step386776 : Forces 13 101 14 [1,10,8,0,9,5,7,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386777 : Forces 13 101 14 [1,10,8,13,9,5,7,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step386778 : Forces 13 101 14 [1,10,8,0,9,5,7,13,3,0,4,2] [] Required := by
  refine priced 10002 [(909,p 0xc98a48b52078c41842082102),(455,p 0x1931491a2106)] ?_
  decide +kernel

theorem step386779 : Forces 13 101 14 [1,10,8,0,9,5,7,0,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317657 : Forces 13 101 13 [1,10,8,0,9,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386778⟩, True.intro⟩, step386779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224238 : Forces 13 101 12 [1,10,8,0,9,5,7,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317657
  decide +kernel

theorem step145365 : Forces 13 101 11 [1,10,8,0,9,5,7,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step224238
  decide +kernel

theorem step145366 : Forces 13 101 11 [1,0,8,10,9,5,7,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step145367 : Forces 13 101 11 [1,0,8,0,9,5,7,10,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step145368 : Forces 13 101 11 [1,0,8,0,9,5,7,0,3,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step84336 : Forces 13 101 10 [1,0,8,0,9,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145365⟩, True.intro⟩, step145366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145367⟩, True.intro⟩, step145368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84337 : Forces 13 101 10 [1,0,8,0,0,5,7,9,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step84338 : Forces 13 101 10 [1,0,8,0,0,5,7,0,3,9,4,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step40643 : Forces 13 101 9 [1,0,8,0,0,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84334⟩, True.intro⟩, step84335⟩, step84336⟩, True.intro⟩, True.intro⟩, step84337⟩, True.intro⟩, step84338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40644 : Forces 13 101 9 [1,0,0,8,0,5,7,0,3,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x32629254941c4a0c3c72905922082),(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step84339 : Forces 13 101 10 [1,0,0,0,8,5,7,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step224239 : Forces 13 101 12 [1,9,0,0,8,5,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step224240 : Forces 13 101 12 [1,9,11,0,8,5,7,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step423594 : Forces 13 101 15 [1,9,0,11,8,5,7,0,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step423595 : Forces 13 101 15 [1,9,14,11,8,5,7,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 6 24 ?_
  decide +kernel

theorem step423596 : Forces 13 101 15 [1,9,0,11,8,5,7,14,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step423597 : Forces 13 101 15 [1,9,0,11,8,5,7,0,3,14,4,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step386780 : Forces 13 101 14 [1,9,0,11,8,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step423594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423596⟩, True.intro⟩, step423597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317658 : Forces 13 101 13 [1,9,0,11,8,5,7,0,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step386780
  decide +kernel

theorem step224241 : Forces 13 101 12 [1,9,0,11,8,5,7,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317658
  decide +kernel

theorem step224242 : Forces 13 101 12 [1,9,0,0,8,5,7,11,3,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step224243 : Forces 13 101 12 [1,9,0,0,8,5,7,0,3,11,4,2] [] Required := by
  refine collision 4 7 8 12 20 ?_
  decide +kernel

theorem step145369 : Forces 13 101 11 [1,9,0,0,8,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224240⟩, step224241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224242⟩, True.intro⟩, step224243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84340 : Forces 13 101 10 [1,9,0,0,8,5,7,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145369
  decide +kernel

theorem step145370 : Forces 13 101 11 [1,0,9,0,8,5,7,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145371 : Forces 13 101 11 [1,10,9,0,8,5,7,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step145372 : Forces 13 101 11 [1,0,9,10,8,5,7,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step145373 : Forces 13 101 11 [1,0,9,0,8,5,7,10,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step145374 : Forces 13 101 11 [1,0,9,0,8,5,7,0,3,10,4,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step84341 : Forces 13 101 10 [1,0,9,0,8,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145371⟩, True.intro⟩, step145372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145373⟩, True.intro⟩, step145374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84342 : Forces 13 101 10 [1,0,0,9,8,5,7,0,3,0,4,2] [] Required := by
  refine priced 10001 [(345,p 0x19314932620e290612828941079a3082),(766,p 0x64c52499283884185922082),(153,p 0xc98a48942038a1082)] ?_
  decide +kernel

theorem step84343 : Forces 13 101 10 [1,0,0,0,8,5,7,9,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step84344 : Forces 13 101 10 [1,0,0,0,8,5,7,0,3,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step40645 : Forces 13 101 9 [1,0,0,0,8,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84340⟩, step84341⟩, step84342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84343⟩, True.intro⟩, step84344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40646 : Forces 13 101 9 [1,0,0,0,0,5,7,8,3,0,4,2] [] Required := by
  refine priced 9998 [(714,p 0x326292314818a38b51899e6922082),(2857,p 0x59238a1082)] ?_
  decide +kernel

theorem step40647 : Forces 13 101 9 [1,0,0,0,0,5,7,0,3,8,4,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step18351 : Forces 13 101 8 [1,0,0,0,0,5,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40642⟩, step40643⟩, step40644⟩, step40645⟩, True.intro⟩, True.intro⟩, step40646⟩, True.intro⟩, step40647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18352 : Forces 13 101 8 [1,0,0,0,0,5,0,7,3,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0x64c52462904c939889a6922082),(555,p 0x64c52462904c939889a5922082),(1111,p 0x739c59238a1082),(556,p 0x59238a1082)] ?_
  decide +kernel

theorem step18353 : Forces 13 101 8 [1,0,0,0,0,5,0,0,3,7,4,2] [] Required := by
  refine priced 10000 [(357,p 0x1954939889e6922082),(119,p 0x134c839879a4922082),(238,p 0x1344739879a48e1882),(1429,p 0x1344739869638e1882),(238,p 0x133c739869638a1082)] ?_
  decide +kernel

theorem step18354 : Forces 13 101 8 [1,0,0,0,0,0,5,0,3,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

end Pure13L101
