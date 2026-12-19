import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40684 : Forces 13 101 9 [1,4,6,0,0,7,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step40685 : Forces 13 101 9 [1,4,6,8,0,7,0,0,0,3,0,2] [] Required := by
  refine priced 9999 [(263,p 0x64c5a8caa990730f18a40c51852882942),(263,p 0x64c5a8caa890730f18a40c51852882942),(263,p 0xc98b51955120e61e3148),(790,p 0xc98b51555120e61a2948),(263,p 0xc98b5155511ce61a2948),(263,p 0xc98b5154d11ce61a2948)] ?_
  decide +kernel

theorem step84434 : Forces 13 101 10 [1,4,6,0,8,7,0,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step84435 : Forces 13 101 10 [1,4,6,9,8,7,0,0,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step317893 : Forces 13 101 13 [1,4,6,0,8,7,9,0,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step317894 : Forces 13 101 13 [1,4,6,12,8,7,9,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step386871 : Forces 13 101 14 [1,4,6,0,8,7,9,12,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386872 : Forces 13 101 14 [1,4,6,13,8,7,9,12,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step386873 : Forces 13 101 14 [1,4,6,0,8,7,9,12,13,3,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step386874 : Forces 13 101 14 [1,4,6,0,8,7,9,12,0,3,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step317895 : Forces 13 101 13 [1,4,6,0,8,7,9,12,0,3,0,2] [] Required := by
  refine splitGap ?_ step386871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386873⟩, True.intro⟩, step386874⟩, True.intro⟩
  decide +kernel

theorem step317896 : Forces 13 101 13 [1,4,6,0,8,7,9,0,12,3,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step317897 : Forces 13 101 13 [1,4,6,0,8,7,9,0,0,3,12,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step224438 : Forces 13 101 12 [1,4,6,0,8,7,9,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step317893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317895⟩, step317896⟩, True.intro⟩, step317897⟩, True.intro⟩
  decide +kernel

theorem step145479 : Forces 13 101 11 [1,4,6,0,8,7,9,0,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224438
  decide +kernel

theorem step84436 : Forces 13 101 10 [1,4,6,0,8,7,9,0,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145479
  decide +kernel

theorem step317898 : Forces 13 101 13 [1,4,6,0,8,7,0,9,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step317899 : Forces 13 101 13 [1,4,6,12,8,7,0,9,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step386875 : Forces 13 101 14 [1,4,6,0,8,7,12,9,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386876 : Forces 13 101 14 [1,4,6,13,8,7,12,9,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step423629 : Forces 13 101 15 [1,4,6,0,8,7,12,9,13,3,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step423630 : Forces 13 101 15 [1,4,6,14,8,7,12,9,13,3,0,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step423631 : Forces 13 101 15 [1,4,6,0,8,7,12,9,13,3,14,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step386877 : Forces 13 101 14 [1,4,6,0,8,7,12,9,13,3,0,2] [] Required := by
  refine splitGap ?_ step423629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423631⟩, True.intro⟩
  decide +kernel

theorem step386878 : Forces 13 101 14 [1,4,6,0,8,7,12,9,0,3,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step317900 : Forces 13 101 13 [1,4,6,0,8,7,12,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step386875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386877⟩, True.intro⟩, step386878⟩, True.intro⟩
  decide +kernel

theorem step317901 : Forces 13 101 13 [1,4,6,0,8,7,0,9,12,3,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step317902 : Forces 13 101 13 [1,4,6,0,8,7,0,9,0,3,12,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step224439 : Forces 13 101 12 [1,4,6,0,8,7,0,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step317898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317899⟩, True.intro⟩, True.intro⟩, step317900⟩, True.intro⟩, step317901⟩, True.intro⟩, step317902⟩, True.intro⟩
  decide +kernel

theorem step145480 : Forces 13 101 11 [1,4,6,0,8,7,0,9,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224439
  decide +kernel

theorem step84437 : Forces 13 101 10 [1,4,6,0,8,7,0,9,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145480
  decide +kernel

theorem step84438 : Forces 13 101 10 [1,4,6,0,8,7,0,0,9,3,0,2] [] Required := by
  refine priced 10001 [(952,p 0x3262d431692aa90730739468c41852082902),(477,p 0xc98b5113c73982108),(2381,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step84439 : Forces 13 101 10 [1,4,6,0,8,7,0,0,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40686 : Forces 13 101 9 [1,4,6,0,8,7,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84435⟩, True.intro⟩, True.intro⟩, step84436⟩, step84437⟩, step84438⟩, True.intro⟩, step84439⟩, True.intro⟩
  decide +kernel

theorem step84440 : Forces 13 101 10 [1,4,6,0,0,7,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step84441 : Forces 13 101 10 [1,4,6,9,0,7,8,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step317903 : Forces 13 101 13 [1,4,6,0,9,7,8,0,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step317904 : Forces 13 101 13 [1,4,6,12,9,7,8,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step386879 : Forces 13 101 14 [1,4,6,0,9,7,8,12,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386880 : Forces 13 101 14 [1,4,6,13,9,7,8,12,0,3,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step386881 : Forces 13 101 14 [1,4,6,0,9,7,8,12,13,3,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step386882 : Forces 13 101 14 [1,4,6,0,9,7,8,12,0,3,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step317905 : Forces 13 101 13 [1,4,6,0,9,7,8,12,0,3,0,2] [] Required := by
  refine splitGap ?_ step386879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386881⟩, True.intro⟩, step386882⟩, True.intro⟩
  decide +kernel

theorem step317906 : Forces 13 101 13 [1,4,6,0,9,7,8,0,12,3,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step317907 : Forces 13 101 13 [1,4,6,0,9,7,8,0,0,3,12,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step224440 : Forces 13 101 12 [1,4,6,0,9,7,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step317903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317905⟩, step317906⟩, True.intro⟩, step317907⟩, True.intro⟩
  decide +kernel

theorem step145481 : Forces 13 101 11 [1,4,6,0,9,7,8,0,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224440
  decide +kernel

theorem step84442 : Forces 13 101 10 [1,4,6,0,9,7,8,0,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145481
  decide +kernel

theorem step84443 : Forces 13 101 10 [1,4,6,0,0,7,8,9,0,3,0,2] [] Required := by
  refine priced 10002 [(385,p 0x19316a32525029272268a41842082102),(1153,p 0xc98b51529281e58841842082102),(770,p 0x3262d45494a07922106),(384,p 0x294a)] ?_
  decide +kernel

theorem step84444 : Forces 13 101 10 [1,4,6,0,0,7,8,0,9,3,0,2] [] Required := by
  refine priced 9999 [(1333,p 0x3262d431692a520e21061e68a41842082102),(667,p 0x325ad421081a2108)] ?_
  decide +kernel

theorem step84445 : Forces 13 101 10 [1,4,6,0,0,7,8,0,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40687 : Forces 13 101 9 [1,4,6,0,0,7,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84441⟩, step84442⟩, True.intro⟩, True.intro⟩, step84443⟩, step84444⟩, True.intro⟩, step84445⟩, True.intro⟩
  decide +kernel

theorem step84446 : Forces 13 101 10 [1,4,6,0,0,7,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step84447 : Forces 13 101 10 [1,4,6,9,0,7,0,8,0,3,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step317908 : Forces 13 101 13 [1,4,6,0,9,7,0,8,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step317909 : Forces 13 101 13 [1,4,6,12,9,7,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step386883 : Forces 13 101 14 [1,4,6,0,9,7,12,8,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386884 : Forces 13 101 14 [1,4,6,13,9,7,12,8,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step386885 : Forces 13 101 14 [1,4,6,0,9,7,12,8,13,3,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step386886 : Forces 13 101 14 [1,4,6,0,9,7,12,8,0,3,13,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step317910 : Forces 13 101 13 [1,4,6,0,9,7,12,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step386883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386885⟩, True.intro⟩, step386886⟩, True.intro⟩
  decide +kernel

theorem step317911 : Forces 13 101 13 [1,4,6,0,9,7,0,8,12,3,0,2] [] Required := by
  refine priced 10002 [(179,p 0x19316a18b48c5a0a92730839468c41862083102),(535,p 0x19316a18b48c5a0a92730839468c41852082902),(179,p 0x19316a18b48c5a0a90730839468c41852082902),(714,p 0x3262d44473982108)] ?_
  decide +kernel

theorem step317912 : Forces 13 101 13 [1,4,6,0,9,7,0,8,0,3,12,2] [] Required := by
  refine priced 2 [(1,p 0x14948739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step224441 : Forces 13 101 12 [1,4,6,0,9,7,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step317908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317909⟩, True.intro⟩, True.intro⟩, step317910⟩, True.intro⟩, step317911⟩, True.intro⟩, step317912⟩, True.intro⟩
  decide +kernel

theorem step145482 : Forces 13 101 11 [1,4,6,0,9,7,0,8,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224441
  decide +kernel

theorem step84448 : Forces 13 101 10 [1,4,6,0,9,7,0,8,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145482
  decide +kernel

theorem step84449 : Forces 13 101 10 [1,4,6,0,0,7,9,8,0,3,0,2] [] Required := by
  refine priced 10002 [(385,p 0x19316a32525029272268a41842082102),(1153,p 0xc98b51529281e58841842082102),(770,p 0x3262d45494a07922106),(384,p 0x294a)] ?_
  decide +kernel

theorem step84450 : Forces 13 101 10 [1,4,6,0,0,7,0,8,9,3,0,2] [] Required := by
  refine priced 10002 [(455,p 0x3262d4316918b41528e62268c41862083102),(454,p 0x3262d4316918b41524e61e68a41842082102),(455,p 0x3262d44483986922106),(454,p 0x316b1a2108)] ?_
  decide +kernel

theorem step84451 : Forces 13 101 10 [1,4,6,0,0,7,0,8,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40688 : Forces 13 101 9 [1,4,6,0,0,7,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84447⟩, step84448⟩, True.intro⟩, step84449⟩, True.intro⟩, step84450⟩, True.intro⟩, step84451⟩, True.intro⟩
  decide +kernel

theorem step40689 : Forces 13 101 9 [1,4,6,0,0,7,0,0,8,3,0,2] [] Required := by
  refine collision 0 3 8 10 11 ?_
  decide +kernel

theorem step40690 : Forces 13 101 9 [1,4,6,0,0,7,0,0,0,3,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step18365 : Forces 13 101 8 [1,4,6,0,0,7,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40685⟩, step40686⟩, True.intro⟩, step40687⟩, step40688⟩, step40689⟩, True.intro⟩, step40690⟩, True.intro⟩
  decide +kernel

theorem step40691 : Forces 13 101 9 [1,4,6,0,0,0,7,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step40692 : Forces 13 101 9 [1,4,6,8,0,0,7,0,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step84452 : Forces 13 101 10 [1,4,6,0,8,0,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step84453 : Forces 13 101 10 [1,4,6,9,8,0,7,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step317913 : Forces 13 101 13 [1,4,6,0,8,9,7,0,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step317914 : Forces 13 101 13 [1,4,6,12,8,9,7,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step386887 : Forces 13 101 14 [1,4,6,0,8,9,7,12,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386888 : Forces 13 101 14 [1,4,6,13,8,9,7,12,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step386889 : Forces 13 101 14 [1,4,6,0,8,9,7,12,13,3,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step386890 : Forces 13 101 14 [1,4,6,0,8,9,7,12,0,3,13,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step317915 : Forces 13 101 13 [1,4,6,0,8,9,7,12,0,3,0,2] [] Required := by
  refine splitGap ?_ step386887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386889⟩, True.intro⟩, step386890⟩, True.intro⟩
  decide +kernel

theorem step386891 : Forces 13 101 14 [1,4,6,0,8,9,7,0,12,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step386892 : Forces 13 101 14 [1,4,6,13,8,9,7,0,12,3,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step423632 : Forces 13 101 15 [1,4,6,0,8,9,7,13,12,3,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step423633 : Forces 13 101 15 [1,4,6,14,8,9,7,13,12,3,0,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step423634 : Forces 13 101 15 [1,4,6,0,8,9,7,13,12,3,14,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step386893 : Forces 13 101 14 [1,4,6,0,8,9,7,13,12,3,0,2] [] Required := by
  refine splitGap ?_ step423632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423634⟩, True.intro⟩
  decide +kernel

theorem step386894 : Forces 13 101 14 [1,4,6,0,8,9,7,0,12,3,13,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step317916 : Forces 13 101 13 [1,4,6,0,8,9,7,0,12,3,0,2] [] Required := by
  refine splitGap ?_ step386891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386893⟩, True.intro⟩, True.intro⟩, step386894⟩, True.intro⟩
  decide +kernel

theorem step317917 : Forces 13 101 13 [1,4,6,0,8,9,7,0,0,3,12,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step224442 : Forces 13 101 12 [1,4,6,0,8,9,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step317913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317915⟩, step317916⟩, True.intro⟩, step317917⟩, True.intro⟩
  decide +kernel

theorem step145483 : Forces 13 101 11 [1,4,6,0,8,9,7,0,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224442
  decide +kernel

theorem step84454 : Forces 13 101 10 [1,4,6,0,8,9,7,0,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145483
  decide +kernel

theorem step317918 : Forces 13 101 13 [1,4,6,0,8,0,7,9,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step317919 : Forces 13 101 13 [1,4,6,12,8,0,7,9,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step386895 : Forces 13 101 14 [1,4,6,0,8,12,7,9,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386896 : Forces 13 101 14 [1,4,6,13,8,12,7,9,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step386897 : Forces 13 101 14 [1,4,6,0,8,12,7,9,13,3,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step386898 : Forces 13 101 14 [1,4,6,0,8,12,7,9,0,3,13,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step317920 : Forces 13 101 13 [1,4,6,0,8,12,7,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step386895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386897⟩, True.intro⟩, step386898⟩, True.intro⟩
  decide +kernel

theorem step317921 : Forces 13 101 13 [1,4,6,0,8,0,7,9,12,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244731458a41842082102)] ?_
  decide +kernel

theorem step317922 : Forces 13 101 13 [1,4,6,0,8,0,7,9,0,3,12,2] [] Required := by
  refine priced 2 [(1,p 0x1494863182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step224443 : Forces 13 101 12 [1,4,6,0,8,0,7,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step317918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317919⟩, True.intro⟩, step317920⟩, True.intro⟩, True.intro⟩, step317921⟩, True.intro⟩, step317922⟩, True.intro⟩
  decide +kernel

theorem step145484 : Forces 13 101 11 [1,4,6,0,8,0,7,9,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224443
  decide +kernel

theorem step84455 : Forces 13 101 10 [1,4,6,0,8,0,7,9,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145484
  decide +kernel

theorem step84456 : Forces 13 101 10 [1,4,6,0,8,0,7,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262d431692a4a0e3c731458a41842082102),(1666,p 0x8420318c),(1667,p 0x318c)] ?_
  decide +kernel

theorem step84457 : Forces 13 101 10 [1,4,6,0,8,0,7,0,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40693 : Forces 13 101 9 [1,4,6,0,8,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84453⟩, True.intro⟩, step84454⟩, True.intro⟩, step84455⟩, step84456⟩, True.intro⟩, step84457⟩, True.intro⟩
  decide +kernel

theorem step84458 : Forces 13 101 10 [1,4,6,0,0,8,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step84459 : Forces 13 101 10 [1,4,6,9,0,8,7,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step317923 : Forces 13 101 13 [1,4,6,0,9,8,7,0,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step317924 : Forces 13 101 13 [1,4,6,12,9,8,7,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step386899 : Forces 13 101 14 [1,4,6,0,9,8,7,12,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386900 : Forces 13 101 14 [1,4,6,13,9,8,7,12,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step423635 : Forces 13 101 15 [1,4,6,0,9,8,7,12,13,3,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step423636 : Forces 13 101 15 [1,4,6,14,9,8,7,12,13,3,0,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step423637 : Forces 13 101 15 [1,4,6,0,9,8,7,12,13,3,14,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step386901 : Forces 13 101 14 [1,4,6,0,9,8,7,12,13,3,0,2] [] Required := by
  refine splitGap ?_ step423635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423637⟩, True.intro⟩
  decide +kernel

theorem step386902 : Forces 13 101 14 [1,4,6,0,9,8,7,12,0,3,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step317925 : Forces 13 101 13 [1,4,6,0,9,8,7,12,0,3,0,2] [] Required := by
  refine splitGap ?_ step386899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386901⟩, True.intro⟩, step386902⟩, True.intro⟩
  decide +kernel

theorem step317926 : Forces 13 101 13 [1,4,6,0,9,8,7,0,12,3,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step317927 : Forces 13 101 13 [1,4,6,0,9,8,7,0,0,3,12,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step224444 : Forces 13 101 12 [1,4,6,0,9,8,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step317923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317925⟩, step317926⟩, True.intro⟩, step317927⟩, True.intro⟩
  decide +kernel

theorem step145485 : Forces 13 101 11 [1,4,6,0,9,8,7,0,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224444
  decide +kernel

theorem step84460 : Forces 13 101 10 [1,4,6,0,9,8,7,0,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145485
  decide +kernel

theorem step84461 : Forces 13 101 10 [1,4,6,0,0,8,7,9,0,3,0,2] [] Required := by
  refine priced 10002 [(385,p 0x19316a32525029272268a41842082102),(1153,p 0xc98b51529281e58841842082102),(770,p 0x3262d45494a07922106),(384,p 0x294a)] ?_
  decide +kernel

theorem step84462 : Forces 13 101 10 [1,4,6,0,0,8,7,0,9,3,0,2] [] Required := by
  refine priced 9999 [(1333,p 0x3262d431692a520e21061e68a41842082102),(667,p 0x325ad421081a2108)] ?_
  decide +kernel

theorem step84463 : Forces 13 101 10 [1,4,6,0,0,8,7,0,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40694 : Forces 13 101 9 [1,4,6,0,0,8,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84459⟩, step84460⟩, True.intro⟩, True.intro⟩, step84461⟩, step84462⟩, True.intro⟩, step84463⟩, True.intro⟩
  decide +kernel

theorem step84464 : Forces 13 101 10 [1,4,6,0,0,0,7,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step84465 : Forces 13 101 10 [1,4,6,9,0,0,7,8,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step317928 : Forces 13 101 13 [1,4,6,0,9,0,7,8,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step317929 : Forces 13 101 13 [1,4,6,12,9,0,7,8,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step386903 : Forces 13 101 14 [1,4,6,0,9,12,7,8,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386904 : Forces 13 101 14 [1,4,6,13,9,12,7,8,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step386905 : Forces 13 101 14 [1,4,6,0,9,12,7,8,13,3,0,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step386906 : Forces 13 101 14 [1,4,6,0,9,12,7,8,0,3,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step317930 : Forces 13 101 13 [1,4,6,0,9,12,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step386903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386905⟩, True.intro⟩, step386906⟩, True.intro⟩
  decide +kernel

theorem step317931 : Forces 13 101 13 [1,4,6,0,9,0,7,8,12,3,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step317932 : Forces 13 101 13 [1,4,6,0,9,0,7,8,0,3,12,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step224445 : Forces 13 101 12 [1,4,6,0,9,0,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step317928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317929⟩, True.intro⟩, step317930⟩, True.intro⟩, True.intro⟩, step317931⟩, True.intro⟩, step317932⟩, True.intro⟩
  decide +kernel

theorem step145486 : Forces 13 101 11 [1,4,6,0,9,0,7,8,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224445
  decide +kernel

theorem step84466 : Forces 13 101 10 [1,4,6,0,9,0,7,8,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145486
  decide +kernel

theorem step84467 : Forces 13 101 10 [1,4,6,0,0,9,7,8,0,3,0,2] [] Required := by
  refine priced 10002 [(385,p 0x19316a32525029272268a41842082102),(1153,p 0xc98b51529281e58841842082102),(770,p 0x3262d45494a07922106),(384,p 0x294a)] ?_
  decide +kernel

theorem step84468 : Forces 13 101 10 [1,4,6,0,0,0,7,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a278a41852082902),(1,p 0xc98b50c5a489e68841842082102),(1,p 0x64c5a879a2908)] ?_
  decide +kernel

theorem step84469 : Forces 13 101 10 [1,4,6,0,0,0,7,8,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40695 : Forces 13 101 9 [1,4,6,0,0,0,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84465⟩, step84466⟩, step84467⟩, True.intro⟩, True.intro⟩, step84468⟩, True.intro⟩, step84469⟩, True.intro⟩
  decide +kernel

theorem step40696 : Forces 13 101 9 [1,4,6,0,0,0,7,0,8,3,0,2] [] Required := by
  refine collision 0 3 8 10 11 ?_
  decide +kernel

theorem step40697 : Forces 13 101 9 [1,4,6,0,0,0,7,0,0,3,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step18366 : Forces 13 101 8 [1,4,6,0,0,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40692⟩, step40693⟩, step40694⟩, True.intro⟩, step40695⟩, step40696⟩, True.intro⟩, step40697⟩, True.intro⟩
  decide +kernel

theorem step40698 : Forces 13 101 9 [1,4,6,0,0,0,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step40699 : Forces 13 101 9 [1,4,6,8,0,0,0,7,0,3,0,2] [] Required := by
  refine priced 9999 [(251,p 0x64c5a8c9894154d118a40c51862882942),(171,p 0x64c5a8c9894134d118a40c51862882942),(251,p 0x64c5a8c94941344f14a40a51852882942),(164,p 0x3262d46494a09a278a520528c2944),(178,p 0xc98b51525282689e2948),(105,p 0xc98b51525282289a2948),(171,p 0x3262d45494a08a2314a),(181,p 0x3262d45494a089e314a),(101,p 0x3262d44c94a089e314a),(4,p 0xc98b5094a489e314a),(177,p 0xc96b5094a489e314a),(321,p 0x18b5894a479a294a)] ?_
  decide +kernel

theorem step84470 : Forces 13 101 10 [1,4,6,0,8,0,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step84471 : Forces 13 101 10 [1,4,6,9,8,0,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step317933 : Forces 13 101 13 [1,4,6,0,8,9,0,7,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step317934 : Forces 13 101 13 [1,4,6,12,8,9,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step386907 : Forces 13 101 14 [1,4,6,0,8,9,12,7,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386908 : Forces 13 101 14 [1,4,6,13,8,9,12,7,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step386909 : Forces 13 101 14 [1,4,6,0,8,9,12,7,13,3,0,2] [] Required := by
  refine priced 10005 [(938,p 0x19316a18b48c5a068c41852082902),(625,p 0x64c5a82108)] ?_
  decide +kernel

theorem step423638 : Forces 13 101 15 [1,4,6,0,8,9,12,7,0,3,13,2] [14] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step423639 : Forces 13 101 15 [1,4,6,14,8,9,12,7,0,3,13,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step423640 : Forces 13 101 15 [1,4,6,0,8,9,12,7,14,3,13,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step386910 : Forces 13 101 14 [1,4,6,0,8,9,12,7,0,3,13,2] [] Required := by
  refine splitGap ?_ step423638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317935 : Forces 13 101 13 [1,4,6,0,8,9,12,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step386907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386909⟩, True.intro⟩, step386910⟩, True.intro⟩
  decide +kernel

theorem step317936 : Forces 13 101 13 [1,4,6,0,8,9,0,7,12,3,0,2] [] Required := by
  refine priced 10002 [(179,p 0x19316a18b48c5a0a92730839468c41862083102),(535,p 0x19316a18b48c5a0a92730839468c41852082902),(179,p 0x19316a18b48c5a0a90730839468c41852082902),(714,p 0x3262d44473982108)] ?_
  decide +kernel

theorem step317937 : Forces 13 101 13 [1,4,6,0,8,9,0,7,0,3,12,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step224446 : Forces 13 101 12 [1,4,6,0,8,9,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step317933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317934⟩, True.intro⟩, True.intro⟩, step317935⟩, True.intro⟩, step317936⟩, True.intro⟩, step317937⟩, True.intro⟩
  decide +kernel

theorem step145487 : Forces 13 101 11 [1,4,6,0,8,9,0,7,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224446
  decide +kernel

theorem step84472 : Forces 13 101 10 [1,4,6,0,8,9,0,7,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145487
  decide +kernel

theorem step317938 : Forces 13 101 13 [1,4,6,0,8,0,9,7,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step317939 : Forces 13 101 13 [1,4,6,12,8,0,9,7,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step386911 : Forces 13 101 14 [1,4,6,0,8,12,9,7,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386912 : Forces 13 101 14 [1,4,6,13,8,12,9,7,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step386913 : Forces 13 101 14 [1,4,6,0,8,12,9,7,13,3,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step386914 : Forces 13 101 14 [1,4,6,0,8,12,9,7,0,3,13,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step317940 : Forces 13 101 13 [1,4,6,0,8,12,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step386911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386913⟩, True.intro⟩, step386914⟩, True.intro⟩
  decide +kernel

theorem step317941 : Forces 13 101 13 [1,4,6,0,8,0,9,7,12,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244731458a41842082102)] ?_
  decide +kernel

theorem step317942 : Forces 13 101 13 [1,4,6,0,8,0,9,7,0,3,12,2] [] Required := by
  refine priced 2 [(1,p 0x1494863182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step224447 : Forces 13 101 12 [1,4,6,0,8,0,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step317938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317939⟩, True.intro⟩, step317940⟩, True.intro⟩, True.intro⟩, step317941⟩, True.intro⟩, step317942⟩, True.intro⟩
  decide +kernel

theorem step145488 : Forces 13 101 11 [1,4,6,0,8,0,9,7,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224447
  decide +kernel

theorem step84473 : Forces 13 101 10 [1,4,6,0,8,0,9,7,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145488
  decide +kernel

theorem step84474 : Forces 13 101 10 [1,4,6,0,8,0,0,7,9,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41754931489041862083102),(104,p 0x3262d4316918b41754931478e41862083102),(48,p 0x3262d4316918b41754831478e41862083102),(19,p 0x3262d4316918b41744831478e41852082902),(200,p 0x3262d4316918b41744831468c41852082902),(200,p 0x3262d4316918b41544831468c41852082902),(19,p 0x3262d4316916b41544831468c41852082902),(19,p 0x3262d4316916b41144731468a41852082902),(57,p 0x3262d4316916b41144731458a41842082102),(38,p 0x19316a18b49144731458a41842082102),(19,p 0xc98b51144631458a41842082102),(915,p 0x3262d444f18c5122106)] ?_
  decide +kernel

theorem step84475 : Forces 13 101 10 [1,4,6,0,8,0,0,7,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40700 : Forces 13 101 9 [1,4,6,0,8,0,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84471⟩, True.intro⟩, step84472⟩, step84473⟩, True.intro⟩, step84474⟩, True.intro⟩, step84475⟩, True.intro⟩
  decide +kernel

theorem step84476 : Forces 13 101 10 [1,4,6,0,0,8,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step84477 : Forces 13 101 10 [1,4,6,9,0,8,0,7,0,3,0,2] [] Required := by
  refine priced 10000 [(217,p 0x3262d464c4a0a9473111ca40c51862883142),(326,p 0x3262d464c4a0a94730f18a40c51852882942),(218,p 0x64c5a8a94941320e61a2948),(1196,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step317943 : Forces 13 101 13 [1,4,6,0,9,8,0,7,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step317944 : Forces 13 101 13 [1,4,6,12,9,8,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step386915 : Forces 13 101 14 [1,4,6,0,9,8,12,7,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386916 : Forces 13 101 14 [1,4,6,13,9,8,12,7,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step386917 : Forces 13 101 14 [1,4,6,0,9,8,12,7,13,3,0,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step386918 : Forces 13 101 14 [1,4,6,0,9,8,12,7,0,3,13,2] [] Required := by
  refine priced 2 [(1,p 0x2929122106)] ?_
  decide +kernel

theorem step317945 : Forces 13 101 13 [1,4,6,0,9,8,12,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step386915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386917⟩, True.intro⟩, step386918⟩, True.intro⟩
  decide +kernel

theorem step317946 : Forces 13 101 13 [1,4,6,0,9,8,0,7,12,3,0,2] [] Required := by
  refine priced 10002 [(179,p 0x19316a18b48c5a0a92730839468c41862083102),(535,p 0x19316a18b48c5a0a92730839468c41852082902),(179,p 0x19316a18b48c5a0a90730839468c41852082902),(714,p 0x3262d44473982108)] ?_
  decide +kernel

theorem step317947 : Forces 13 101 13 [1,4,6,0,9,8,0,7,0,3,12,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step224448 : Forces 13 101 12 [1,4,6,0,9,8,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step317943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317944⟩, True.intro⟩, True.intro⟩, step317945⟩, True.intro⟩, step317946⟩, True.intro⟩, step317947⟩, True.intro⟩
  decide +kernel

theorem step145489 : Forces 13 101 11 [1,4,6,0,9,8,0,7,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224448
  decide +kernel

theorem step84478 : Forces 13 101 10 [1,4,6,0,9,8,0,7,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145489
  decide +kernel

theorem step84479 : Forces 13 101 10 [1,4,6,0,0,8,9,7,0,3,0,2] [] Required := by
  refine priced 10002 [(385,p 0x19316a32525029272268a41842082102),(1153,p 0xc98b51529281e58841842082102),(770,p 0x3262d45494a07922106),(384,p 0x294a)] ?_
  decide +kernel

theorem step84480 : Forces 13 101 10 [1,4,6,0,0,8,0,7,9,3,0,2] [] Required := by
  refine priced 10002 [(455,p 0x3262d4316918b41528e62268c41862083102),(454,p 0x3262d4316918b41524e61e68a41842082102),(455,p 0x3262d44483986922106),(454,p 0x316b1a2108)] ?_
  decide +kernel

theorem step84481 : Forces 13 101 10 [1,4,6,0,0,8,0,7,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40701 : Forces 13 101 9 [1,4,6,0,0,8,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84477⟩, step84478⟩, True.intro⟩, step84479⟩, True.intro⟩, step84480⟩, True.intro⟩, step84481⟩, True.intro⟩
  decide +kernel

theorem step84482 : Forces 13 101 10 [1,4,6,0,0,0,8,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step84483 : Forces 13 101 10 [1,4,6,9,0,0,8,7,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step317948 : Forces 13 101 13 [1,4,6,0,9,0,8,7,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step317949 : Forces 13 101 13 [1,4,6,12,9,0,8,7,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step386919 : Forces 13 101 14 [1,4,6,0,9,12,8,7,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386920 : Forces 13 101 14 [1,4,6,13,9,12,8,7,0,3,0,2] [] Required := by
  refine priced 10001 [(10,p 0xc98b51931281893894984a4a),(818,p 0x3262d464a4a04a4e),(720,p 0x3262d45c94a04a4e),(99,p 0x19316a2e4a50),(20,p 0x64c5a84a52),(118,p 0xc5ac4a52),(582,p 0x5ad6)] ?_
  decide +kernel

theorem step386921 : Forces 13 101 14 [1,4,6,0,9,12,8,7,13,3,0,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step386922 : Forces 13 101 14 [1,4,6,0,9,12,8,7,0,3,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step317950 : Forces 13 101 13 [1,4,6,0,9,12,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step386919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386921⟩, True.intro⟩, step386922⟩, True.intro⟩
  decide +kernel

theorem step317951 : Forces 13 101 13 [1,4,6,0,9,0,8,7,12,3,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step317952 : Forces 13 101 13 [1,4,6,0,9,0,8,7,0,3,12,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step224449 : Forces 13 101 12 [1,4,6,0,9,0,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step317948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317949⟩, True.intro⟩, step317950⟩, True.intro⟩, True.intro⟩, step317951⟩, True.intro⟩, step317952⟩, True.intro⟩
  decide +kernel

theorem step145490 : Forces 13 101 11 [1,4,6,0,9,0,8,7,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224449
  decide +kernel

theorem step84484 : Forces 13 101 10 [1,4,6,0,9,0,8,7,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145490
  decide +kernel

theorem step84485 : Forces 13 101 10 [1,4,6,0,0,9,8,7,0,3,0,2] [] Required := by
  refine priced 10002 [(385,p 0x19316a32525029272268a41842082102),(1153,p 0xc98b51529281e58841842082102),(770,p 0x3262d45494a07922106),(384,p 0x294a)] ?_
  decide +kernel

theorem step84486 : Forces 13 101 10 [1,4,6,0,0,0,8,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a278a41852082902),(1,p 0xc98b50c5a489e68841842082102),(1,p 0x64c5a879a2908)] ?_
  decide +kernel

theorem step84487 : Forces 13 101 10 [1,4,6,0,0,0,8,7,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40702 : Forces 13 101 9 [1,4,6,0,0,0,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84483⟩, step84484⟩, step84485⟩, True.intro⟩, True.intro⟩, step84486⟩, True.intro⟩, step84487⟩, True.intro⟩
  decide +kernel

theorem step40703 : Forces 13 101 9 [1,4,6,0,0,0,0,7,8,3,0,2] [] Required := by
  refine collision 0 3 8 10 11 ?_
  decide +kernel

theorem step40704 : Forces 13 101 9 [1,4,6,0,0,0,0,7,0,3,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step18367 : Forces 13 101 8 [1,4,6,0,0,0,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step40698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40699⟩, step40700⟩, step40701⟩, step40702⟩, True.intro⟩, step40703⟩, True.intro⟩, step40704⟩, True.intro⟩
  decide +kernel

theorem step18368 : Forces 13 101 8 [1,4,6,0,0,0,0,0,7,3,0,2] [] Required := by
  refine collision 1 3 8 10 10 ?_
  decide +kernel

theorem step18369 : Forces 13 101 8 [1,4,6,0,0,0,0,0,0,3,7,2] [] Required := by
  refine collision 1 3 9 11 10 ?_
  decide +kernel

theorem step18370 : Forces 13 101 8 [1,4,0,6,0,0,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step18371 : Forces 13 101 8 [1,4,7,6,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0xc98b51965755320a41051862883142),(104,p 0xc98b5196575531ca40e51862883142),(48,p 0xc98b5196575511ca40e51862883142),(19,p 0xc98b5196574511ca40e51852882942),(200,p 0xc98b51965745118a40c51852882942),(200,p 0xc98b51965545118a40c51852882942),(19,p 0xc98b5195d545118a40c51852882942),(19,p 0xc98b5195d144f18a40a51852882942),(57,p 0x3262d46574513c52902946),(38,p 0x3262d46554513c52902946),(19,p 0x3262d45554513452902946),(915,p 0x64c5a8aa289e314a)] ?_
  decide +kernel

end Pure13L101
