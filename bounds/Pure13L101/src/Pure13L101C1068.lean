import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34711 : Forces 13 101 9 [1,4,0,3,0,6,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step34712 : Forces 13 101 9 [1,4,8,3,0,6,0,0,7,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x65931492a990730f1ca40e51862883142),(208,p 0xcb252925511ce61a2948),(625,p 0xcb252924d11ce61a2948),(1458,p 0x32a94a4933c7398294a),(625,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step34713 : Forces 13 101 9 [1,4,0,3,8,6,0,0,7,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314932a92730839439c834618830c2),(834,p 0x19294a2239ce),(833,p 0x64a52839ce)] ?_
  decide +kernel

theorem step34714 : Forces 13 101 9 [1,4,0,3,0,6,8,0,7,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step74083 : Forces 13 101 10 [1,4,0,3,0,6,0,8,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74084 : Forces 13 101 10 [1,4,9,3,0,6,0,8,7,0,0,2] [] Required := by
  refine priced 10004 [(455,p 0x32c98a48c520a94730f1ca40c51862883142),(454,p 0x32c94a4911ce61a2948),(909,p 0xc98a5111ce61a2948),(455,p 0x325294447398294a)] ?_
  decide +kernel

theorem step74085 : Forces 13 101 10 [1,4,0,3,9,6,0,8,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step74086 : Forces 13 101 10 [1,4,0,3,0,6,9,8,7,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step74087 : Forces 13 101 10 [1,4,0,3,0,6,0,8,7,9,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step133712 : Forces 13 101 11 [1,4,0,3,0,6,0,8,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133713 : Forces 13 101 11 [1,4,10,3,0,6,0,8,7,0,9,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step133714 : Forces 13 101 11 [1,4,0,3,10,6,0,8,7,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730839441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step301821 : Forces 13 101 13 [1,4,0,3,0,6,10,8,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301822 : Forces 13 101 13 [1,4,12,3,0,6,10,8,7,0,9,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step301823 : Forces 13 101 13 [1,4,0,3,12,6,10,8,7,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step301824 : Forces 13 101 13 [1,4,0,3,0,6,10,8,7,12,9,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step209622 : Forces 13 101 12 [1,4,0,3,0,6,10,8,7,0,9,2] [] Required := by
  refine splitGap ?_ step301821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301822⟩, True.intro⟩, step301823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133715 : Forces 13 101 11 [1,4,0,3,0,6,10,8,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step209622
  decide +kernel

theorem step301825 : Forces 13 101 13 [1,4,0,3,0,6,0,8,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step301826 : Forces 13 101 13 [1,4,12,3,0,6,0,8,7,10,9,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step301827 : Forces 13 101 13 [1,4,0,3,12,6,0,8,7,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step301828 : Forces 13 101 13 [1,4,0,3,0,6,12,8,7,10,9,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step209623 : Forces 13 101 12 [1,4,0,3,0,6,0,8,7,10,9,2] [] Required := by
  refine splitGap ?_ step301825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301826⟩, True.intro⟩, step301827⟩, True.intro⟩, step301828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133716 : Forces 13 101 11 [1,4,0,3,0,6,0,8,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step209623
  decide +kernel

theorem step74088 : Forces 13 101 10 [1,4,0,3,0,6,0,8,7,0,9,2] [] Required := by
  refine splitGap ?_ step133712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133713⟩, True.intro⟩, step133714⟩, True.intro⟩, step133715⟩, True.intro⟩, True.intro⟩, step133716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34715 : Forces 13 101 9 [1,4,0,3,0,6,0,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step74083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74084⟩, True.intro⟩, step74085⟩, True.intro⟩, step74086⟩, True.intro⟩, True.intro⟩, step74087⟩, step74088⟩, True.intro⟩
  decide +kernel

theorem step74089 : Forces 13 101 10 [1,4,0,3,0,6,0,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74090 : Forces 13 101 10 [1,4,9,3,0,6,0,0,7,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d431693299273111ca40a51852882942),(2,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step74091 : Forces 13 101 10 [1,4,0,3,9,6,0,0,7,8,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step74092 : Forces 13 101 10 [1,4,0,3,0,6,9,0,7,8,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step74093 : Forces 13 101 10 [1,4,0,3,0,6,0,9,7,8,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step133717 : Forces 13 101 11 [1,4,0,3,0,6,0,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133718 : Forces 13 101 11 [1,4,10,3,0,6,0,0,7,8,9,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step133719 : Forces 13 101 11 [1,4,0,3,10,6,0,0,7,8,9,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step133720 : Forces 13 101 11 [1,4,0,3,0,6,10,0,7,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step133721 : Forces 13 101 11 [1,4,0,3,0,6,0,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step74094 : Forces 13 101 10 [1,4,0,3,0,6,0,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step133717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133718⟩, True.intro⟩, step133719⟩, True.intro⟩, step133720⟩, step133721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34716 : Forces 13 101 9 [1,4,0,3,0,6,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step74089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74090⟩, True.intro⟩, step74091⟩, True.intro⟩, step74092⟩, step74093⟩, True.intro⟩, True.intro⟩, step74094⟩, True.intro⟩
  decide +kernel

theorem step74095 : Forces 13 101 10 [1,4,0,3,0,6,0,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74096 : Forces 13 101 10 [1,4,9,3,0,6,0,0,7,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step209624 : Forces 13 101 12 [1,4,0,3,9,6,0,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step209625 : Forces 13 101 12 [1,4,11,3,9,6,0,0,7,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step209626 : Forces 13 101 12 [1,4,0,3,9,6,11,0,7,0,8,2] [] Required := by
  refine priced 10001 [(526,p 0xc98a4992907128309414420834618830c2),(527,p 0x32629254941c420c2c418820c2),(1052,p 0x5294)] ?_
  decide +kernel

theorem step209627 : Forces 13 101 12 [1,4,0,3,9,6,0,11,7,0,8,2] [] Required := by
  refine collision 3 6 7 9 18 ?_
  decide +kernel

theorem step209628 : Forces 13 101 12 [1,4,0,3,9,6,0,0,7,11,8,2] [] Required := by
  refine collision 3 6 8 10 18 ?_
  decide +kernel

theorem step133722 : Forces 13 101 11 [1,4,0,3,9,6,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step209624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209626⟩, step209627⟩, True.intro⟩, step209628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74097 : Forces 13 101 10 [1,4,0,3,9,6,0,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133722
  decide +kernel

theorem step209629 : Forces 13 101 12 [1,4,0,3,0,6,9,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step209630 : Forces 13 101 12 [1,4,11,3,0,6,9,0,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step301829 : Forces 13 101 13 [1,4,0,3,11,6,9,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step301830 : Forces 13 101 13 [1,4,12,3,11,6,9,0,7,0,8,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step301831 : Forces 13 101 13 [1,4,0,3,11,6,9,12,7,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step301832 : Forces 13 101 13 [1,4,0,3,11,6,9,0,7,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step209631 : Forces 13 101 12 [1,4,0,3,11,6,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step301829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301831⟩, True.intro⟩, step301832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301833 : Forces 13 101 13 [1,4,0,3,0,6,9,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301834 : Forces 13 101 13 [1,4,12,3,0,6,9,11,7,0,8,2] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step301835 : Forces 13 101 13 [1,4,0,3,12,6,9,11,7,0,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step301836 : Forces 13 101 13 [1,4,0,3,0,6,9,11,7,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step209632 : Forces 13 101 12 [1,4,0,3,0,6,9,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step301833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301834⟩, True.intro⟩, step301835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301837 : Forces 13 101 13 [1,4,0,3,0,6,9,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step301838 : Forces 13 101 13 [1,4,12,3,0,6,9,0,7,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step301839 : Forces 13 101 13 [1,4,0,3,12,6,9,0,7,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step301840 : Forces 13 101 13 [1,4,0,3,0,6,9,12,7,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step209633 : Forces 13 101 12 [1,4,0,3,0,6,9,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step301837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301838⟩, True.intro⟩, step301839⟩, True.intro⟩, True.intro⟩, step301840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133723 : Forces 13 101 11 [1,4,0,3,0,6,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step209629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209630⟩, True.intro⟩, step209631⟩, True.intro⟩, True.intro⟩, step209632⟩, True.intro⟩, step209633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74098 : Forces 13 101 10 [1,4,0,3,0,6,9,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133723
  decide +kernel

theorem step209634 : Forces 13 101 12 [1,4,0,3,0,6,0,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209635 : Forces 13 101 12 [1,4,11,3,0,6,0,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step301841 : Forces 13 101 13 [1,4,0,3,11,6,0,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step301842 : Forces 13 101 13 [1,4,12,3,11,6,0,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step301843 : Forces 13 101 13 [1,4,0,3,11,6,12,9,7,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step301844 : Forces 13 101 13 [1,4,0,3,11,6,0,9,7,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step209636 : Forces 13 101 12 [1,4,0,3,11,6,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step301841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301843⟩, True.intro⟩, True.intro⟩, step301844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301845 : Forces 13 101 13 [1,4,0,3,0,6,11,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301846 : Forces 13 101 13 [1,4,12,3,0,6,11,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step301847 : Forces 13 101 13 [1,4,0,3,12,6,11,9,7,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step301848 : Forces 13 101 13 [1,4,0,3,0,6,11,9,7,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step209637 : Forces 13 101 12 [1,4,0,3,0,6,11,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step301845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301846⟩, True.intro⟩, step301847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301849 : Forces 13 101 13 [1,4,0,3,0,6,0,9,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step301850 : Forces 13 101 13 [1,4,12,3,0,6,0,9,7,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step301851 : Forces 13 101 13 [1,4,0,3,12,6,0,9,7,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step301852 : Forces 13 101 13 [1,4,0,3,0,6,12,9,7,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step209638 : Forces 13 101 12 [1,4,0,3,0,6,0,9,7,11,8,2] [] Required := by
  refine splitGap ?_ step301849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301850⟩, True.intro⟩, step301851⟩, True.intro⟩, step301852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133724 : Forces 13 101 11 [1,4,0,3,0,6,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step209634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209635⟩, True.intro⟩, step209636⟩, True.intro⟩, step209637⟩, True.intro⟩, True.intro⟩, step209638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74099 : Forces 13 101 10 [1,4,0,3,0,6,0,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133724
  decide +kernel

theorem step209639 : Forces 13 101 12 [1,4,0,3,0,6,0,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209640 : Forces 13 101 12 [1,4,11,3,0,6,0,0,7,9,8,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step209641 : Forces 13 101 12 [1,4,0,3,11,6,0,0,7,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step209642 : Forces 13 101 12 [1,4,0,3,0,6,11,0,7,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step301853 : Forces 13 101 13 [1,4,0,3,0,6,0,11,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step301854 : Forces 13 101 13 [1,4,12,3,0,6,0,11,7,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step301855 : Forces 13 101 13 [1,4,0,3,12,6,0,11,7,9,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step301856 : Forces 13 101 13 [1,4,0,3,0,6,12,11,7,9,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step209643 : Forces 13 101 12 [1,4,0,3,0,6,0,11,7,9,8,2] [] Required := by
  refine splitGap ?_ step301853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301854⟩, True.intro⟩, step301855⟩, True.intro⟩, step301856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133725 : Forces 13 101 11 [1,4,0,3,0,6,0,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step209639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209640⟩, True.intro⟩, step209641⟩, True.intro⟩, step209642⟩, step209643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74100 : Forces 13 101 10 [1,4,0,3,0,6,0,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step133725
  decide +kernel

theorem step34717 : Forces 13 101 9 [1,4,0,3,0,6,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step74095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74096⟩, True.intro⟩, step74097⟩, True.intro⟩, step74098⟩, step74099⟩, True.intro⟩, step74100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15473 : Forces 13 101 8 [1,4,0,3,0,6,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step34711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34712⟩, True.intro⟩, step34713⟩, True.intro⟩, step34714⟩, step34715⟩, True.intro⟩, step34716⟩, step34717⟩, True.intro⟩
  decide +kernel

theorem step34718 : Forces 13 101 9 [1,4,0,3,0,6,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step34719 : Forces 13 101 9 [1,4,8,3,0,6,0,0,0,7,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51555120e61a3148),(1,p 0xc98b51544f1ce61a3148)] ?_
  decide +kernel

theorem step34720 : Forces 13 101 9 [1,4,0,3,8,6,0,0,0,7,0,2] [] Required := by
  refine priced 10002 [(455,p 0x64c5a8cb2a92730839441c834618830c2),(454,p 0x64c5a8caa990730739439c834518828c2),(1818,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step74101 : Forces 13 101 10 [1,4,0,3,0,6,8,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74102 : Forces 13 101 10 [1,4,9,3,0,6,8,0,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step74103 : Forces 13 101 10 [1,4,0,3,9,6,8,0,0,7,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d46592907128308414420834618830c2),(555,p 0xc98b5194c841c420c24418820c2),(1111,p 0x316b264210)] ?_
  decide +kernel

theorem step133726 : Forces 13 101 11 [1,4,0,3,0,6,8,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133727 : Forces 13 101 11 [1,4,10,3,0,6,8,9,0,7,0,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step133728 : Forces 13 101 11 [1,4,0,3,10,6,8,9,0,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step133729 : Forces 13 101 11 [1,4,0,3,0,6,8,9,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step133730 : Forces 13 101 11 [1,4,0,3,0,6,8,9,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step74104 : Forces 13 101 10 [1,4,0,3,0,6,8,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step133726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133727⟩, True.intro⟩, step133728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133729⟩, True.intro⟩, step133730⟩, True.intro⟩
  decide +kernel

theorem step74105 : Forces 13 101 10 [1,4,0,3,0,6,8,0,9,7,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step133731 : Forces 13 101 11 [1,4,0,3,0,6,8,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step133732 : Forces 13 101 11 [1,4,10,3,0,6,8,0,0,7,9,2] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step133733 : Forces 13 101 11 [1,4,0,3,10,6,8,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step133734 : Forces 13 101 11 [1,4,0,3,0,6,8,10,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step133735 : Forces 13 101 11 [1,4,0,3,0,6,8,0,10,7,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74106 : Forces 13 101 10 [1,4,0,3,0,6,8,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step133731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133732⟩, True.intro⟩, step133733⟩, True.intro⟩, True.intro⟩, step133734⟩, step133735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34721 : Forces 13 101 9 [1,4,0,3,0,6,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step74101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74102⟩, True.intro⟩, step74103⟩, True.intro⟩, True.intro⟩, step74104⟩, step74105⟩, True.intro⟩, step74106⟩, True.intro⟩
  decide +kernel

theorem step74107 : Forces 13 101 10 [1,4,0,3,0,6,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74108 : Forces 13 101 10 [1,4,9,3,0,6,0,8,0,7,0,2] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0a9473111ca40c51862883142),(555,p 0x64c5a8a94941320e61a3148),(1389,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step74109 : Forces 13 101 10 [1,4,0,3,9,6,0,8,0,7,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step133736 : Forces 13 101 11 [1,4,0,3,0,6,9,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133737 : Forces 13 101 11 [1,4,10,3,0,6,9,8,0,7,0,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step133738 : Forces 13 101 11 [1,4,0,3,10,6,9,8,0,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step133739 : Forces 13 101 11 [1,4,0,3,0,6,9,8,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step133740 : Forces 13 101 11 [1,4,0,3,0,6,9,8,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step74110 : Forces 13 101 10 [1,4,0,3,0,6,9,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step133736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133737⟩, True.intro⟩, step133738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133739⟩, True.intro⟩, step133740⟩, True.intro⟩
  decide +kernel

theorem step133741 : Forces 13 101 11 [1,4,0,3,0,6,0,8,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133742 : Forces 13 101 11 [1,4,10,3,0,6,0,8,9,7,0,2] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step133743 : Forces 13 101 11 [1,4,0,3,10,6,0,8,9,7,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step133744 : Forces 13 101 11 [1,4,0,3,0,6,10,8,9,7,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step133745 : Forces 13 101 11 [1,4,0,3,0,6,0,8,9,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step74111 : Forces 13 101 10 [1,4,0,3,0,6,0,8,9,7,0,2] [] Required := by
  refine splitGap ?_ step133741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133742⟩, True.intro⟩, step133743⟩, True.intro⟩, step133744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133745⟩, True.intro⟩
  decide +kernel

theorem step133746 : Forces 13 101 11 [1,4,0,3,0,6,0,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133747 : Forces 13 101 11 [1,4,10,3,0,6,0,8,0,7,9,2] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step133748 : Forces 13 101 11 [1,4,0,3,10,6,0,8,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step133749 : Forces 13 101 11 [1,4,0,3,0,6,10,8,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step133750 : Forces 13 101 11 [1,4,0,3,0,6,0,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step74112 : Forces 13 101 10 [1,4,0,3,0,6,0,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step133746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133747⟩, True.intro⟩, step133748⟩, True.intro⟩, step133749⟩, True.intro⟩, step133750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34722 : Forces 13 101 9 [1,4,0,3,0,6,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step74107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74108⟩, True.intro⟩, step74109⟩, True.intro⟩, step74110⟩, True.intro⟩, step74111⟩, True.intro⟩, step74112⟩, True.intro⟩
  decide +kernel

theorem step74113 : Forces 13 101 10 [1,4,0,3,0,6,0,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74114 : Forces 13 101 10 [1,4,9,3,0,6,0,0,8,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d431693299273111ca40a51852882942),(2,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step74115 : Forces 13 101 10 [1,4,0,3,9,6,0,0,8,7,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step74116 : Forces 13 101 10 [1,4,0,3,0,6,9,0,8,7,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step133751 : Forces 13 101 11 [1,4,0,3,0,6,0,9,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133752 : Forces 13 101 11 [1,4,10,3,0,6,0,9,8,7,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step133753 : Forces 13 101 11 [1,4,0,3,10,6,0,9,8,7,0,2] [] Required := by
  refine priced 12 [(1,p 0x19316a18b48c5a0a94730939439c834618830c2)] ?_
  decide +kernel

theorem step133754 : Forces 13 101 11 [1,4,0,3,0,6,10,9,8,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step133755 : Forces 13 101 11 [1,4,0,3,0,6,0,9,8,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step74117 : Forces 13 101 10 [1,4,0,3,0,6,0,9,8,7,0,2] [] Required := by
  refine splitGap ?_ step133751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133752⟩, True.intro⟩, step133753⟩, True.intro⟩, step133754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133755⟩, True.intro⟩
  decide +kernel

theorem step133756 : Forces 13 101 11 [1,4,0,3,0,6,0,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133757 : Forces 13 101 11 [1,4,10,3,0,6,0,0,8,7,9,2] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step133758 : Forces 13 101 11 [1,4,0,3,10,6,0,0,8,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step133759 : Forces 13 101 11 [1,4,0,3,0,6,10,0,8,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step133760 : Forces 13 101 11 [1,4,0,3,0,6,0,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step74118 : Forces 13 101 10 [1,4,0,3,0,6,0,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step133756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133757⟩, True.intro⟩, step133758⟩, True.intro⟩, step133759⟩, step133760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34723 : Forces 13 101 9 [1,4,0,3,0,6,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step74113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74114⟩, True.intro⟩, step74115⟩, True.intro⟩, step74116⟩, step74117⟩, True.intro⟩, True.intro⟩, step74118⟩, True.intro⟩
  decide +kernel

theorem step74119 : Forces 13 101 10 [1,4,0,3,0,6,0,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74120 : Forces 13 101 10 [1,4,9,3,0,6,0,0,0,7,8,2] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step74121 : Forces 13 101 10 [1,4,0,3,9,6,0,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step74122 : Forces 13 101 10 [1,4,0,3,0,6,9,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step209644 : Forces 13 101 12 [1,4,0,3,0,6,0,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209645 : Forces 13 101 12 [1,4,11,3,0,6,0,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step209646 : Forces 13 101 12 [1,4,0,3,11,6,0,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step209647 : Forces 13 101 12 [1,4,0,3,0,6,11,9,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step301857 : Forces 13 101 13 [1,4,0,3,0,6,0,9,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step301858 : Forces 13 101 13 [1,4,12,3,0,6,0,9,11,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step301859 : Forces 13 101 13 [1,4,0,3,12,6,0,9,11,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step301860 : Forces 13 101 13 [1,4,0,3,0,6,12,9,11,7,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step209648 : Forces 13 101 12 [1,4,0,3,0,6,0,9,11,7,8,2] [] Required := by
  refine splitGap ?_ step301857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301858⟩, True.intro⟩, step301859⟩, True.intro⟩, step301860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133761 : Forces 13 101 11 [1,4,0,3,0,6,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step209644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209645⟩, True.intro⟩, step209646⟩, True.intro⟩, step209647⟩, True.intro⟩, step209648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74123 : Forces 13 101 10 [1,4,0,3,0,6,0,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step133761
  decide +kernel

theorem step209649 : Forces 13 101 12 [1,4,0,3,0,6,0,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209650 : Forces 13 101 12 [1,4,11,3,0,6,0,0,9,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step209651 : Forces 13 101 12 [1,4,0,3,11,6,0,0,9,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step209652 : Forces 13 101 12 [1,4,0,3,0,6,11,0,9,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step301861 : Forces 13 101 13 [1,4,0,3,0,6,0,11,9,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step301862 : Forces 13 101 13 [1,4,12,3,0,6,0,11,9,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step301863 : Forces 13 101 13 [1,4,0,3,12,6,0,11,9,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step376437 : Forces 13 101 14 [1,4,0,3,0,6,12,11,9,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376438 : Forces 13 101 14 [1,4,13,3,0,6,12,11,9,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376439 : Forces 13 101 14 [1,4,0,3,13,6,12,11,9,7,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step301864 : Forces 13 101 13 [1,4,0,3,0,6,12,11,9,7,8,2] [] Required := by
  refine splitGap ?_ step376437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376438⟩, True.intro⟩, step376439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209653 : Forces 13 101 12 [1,4,0,3,0,6,0,11,9,7,8,2] [] Required := by
  refine splitGap ?_ step301861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301862⟩, True.intro⟩, step301863⟩, True.intro⟩, step301864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133762 : Forces 13 101 11 [1,4,0,3,0,6,0,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step209649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209650⟩, True.intro⟩, step209651⟩, True.intro⟩, step209652⟩, step209653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74124 : Forces 13 101 10 [1,4,0,3,0,6,0,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step133762
  decide +kernel

theorem step34724 : Forces 13 101 9 [1,4,0,3,0,6,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step74119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74120⟩, True.intro⟩, step74121⟩, True.intro⟩, step74122⟩, step74123⟩, step74124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15474 : Forces 13 101 8 [1,4,0,3,0,6,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step34718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34719⟩, True.intro⟩, step34720⟩, True.intro⟩, step34721⟩, step34722⟩, step34723⟩, True.intro⟩, step34724⟩, True.intro⟩
  decide +kernel

end Pure13L101
