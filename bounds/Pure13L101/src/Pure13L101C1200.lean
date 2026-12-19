import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36704 : Forces 13 101 9 [1,4,0,0,0,3,6,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step137736 : Forces 13 101 11 [1,4,8,0,0,3,6,0,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step137737 : Forces 13 101 11 [1,4,8,10,0,3,6,0,7,0,0,2] [] Required := by
  refine priced 5002 [(54,p 0x32c98a499290714831320a40e51872883942),(215,p 0x6593149264a0e25061e3148),(376,p 0x6593149264a0e21061e3148),(215,p 0x6592949264a0e21061e3148)] ?_
  decide +kernel

theorem step137738 : Forces 13 101 11 [1,4,8,0,10,3,6,0,7,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step137739 : Forces 13 101 11 [1,4,8,0,0,3,6,10,7,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x65931491e68841842082102),(1,p 0x1954a5247922106)] ?_
  decide +kernel

theorem step137740 : Forces 13 101 11 [1,4,8,0,0,3,6,0,7,10,0,2] [] Required := by
  refine priced 9998 [(161,p 0x3262d4316932520e29062678e41862083102),(645,p 0x3262d431692a4a0e25061e68841842082102),(484,p 0x3262d43169264a0e21061e68841842082102),(968,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step137741 : Forces 13 101 11 [1,4,8,0,0,3,6,0,7,0,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step77479 : Forces 13 101 10 [1,4,8,0,0,3,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step137736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137737⟩, step137738⟩, True.intro⟩, True.intro⟩, step137739⟩, True.intro⟩, step137740⟩, step137741⟩, True.intro⟩
  decide +kernel

theorem step36705 : Forces 13 101 9 [1,4,8,0,0,3,6,0,7,0,0,2] [] Required := by
  refine advance 5 7 ?_ step77479
  decide +kernel

theorem step36706 : Forces 13 101 9 [1,4,0,8,0,3,6,0,7,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step36707 : Forces 13 101 9 [1,4,0,0,8,3,6,0,7,0,0,2] [] Required := by
  refine priced 9997 [(441,p 0x659314932620e2d061482913c718838c2),(147,p 0x659314932520e29061282913c718838c2),(1177,p 0x64a52818c6),(588,p 0x325294)] ?_
  decide +kernel

theorem step36708 : Forces 13 101 9 [1,4,0,0,0,3,6,8,7,0,0,2] [] Required := by
  refine priced 10001 [(187,p 0x659314918a40c51c628c55344718838c2),(187,p 0x659314914a40a51c528c4cd24418820c2),(841,p 0xcb262923cd24418820c2),(280,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step137742 : Forces 13 101 11 [1,4,0,0,0,3,6,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step137743 : Forces 13 101 11 [1,4,10,0,0,3,6,0,7,8,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step137744 : Forces 13 101 11 [1,4,0,10,0,3,6,0,7,8,0,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262d431692a4a0e25061e394824418820c2),(556,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step214574 : Forces 13 101 12 [1,4,0,0,10,3,6,0,7,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step214575 : Forces 13 101 12 [1,4,11,0,10,3,6,0,7,8,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step214576 : Forces 13 101 12 [1,4,0,11,10,3,6,0,7,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254941c4a0c24418820c2),(834,p 0x64c5a862d24c941c420c24418820c2)] ?_
  decide +kernel

theorem step214577 : Forces 13 101 12 [1,4,0,0,10,3,6,11,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step214578 : Forces 13 101 12 [1,4,0,0,10,3,6,0,7,8,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step137745 : Forces 13 101 11 [1,4,0,0,10,3,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step214574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214575⟩, step214576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214577⟩, True.intro⟩, True.intro⟩, step214578⟩, True.intro⟩
  decide +kernel

theorem step137746 : Forces 13 101 11 [1,4,0,0,0,3,6,10,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step214579 : Forces 13 101 12 [1,4,0,0,0,3,6,0,7,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step214580 : Forces 13 101 12 [1,4,11,0,0,3,6,0,7,8,10,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step214581 : Forces 13 101 12 [1,4,0,11,0,3,6,0,7,8,10,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e314824418820c2),(833,p 0x294a)] ?_
  decide +kernel

theorem step214582 : Forces 13 101 12 [1,4,0,0,11,3,6,0,7,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step214583 : Forces 13 101 12 [1,4,0,0,0,3,6,11,7,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step137747 : Forces 13 101 11 [1,4,0,0,0,3,6,0,7,8,10,2] [] Required := by
  refine splitGap ?_ step214579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214580⟩, step214581⟩, step214582⟩, True.intro⟩, True.intro⟩, step214583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77480 : Forces 13 101 10 [1,4,0,0,0,3,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step137742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137743⟩, step137744⟩, step137745⟩, True.intro⟩, True.intro⟩, step137746⟩, True.intro⟩, True.intro⟩, step137747⟩, True.intro⟩
  decide +kernel

theorem step36709 : Forces 13 101 9 [1,4,0,0,0,3,6,0,7,8,0,2] [] Required := by
  refine advance 5 7 ?_ step77480
  decide +kernel

theorem step214584 : Forces 13 101 12 [1,4,0,0,0,3,6,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step307175 : Forces 13 101 13 [1,4,11,0,0,3,6,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step379676 : Forces 13 101 14 [1,4,11,12,0,3,6,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step379677 : Forces 13 101 14 [1,4,11,12,13,3,6,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step379678 : Forces 13 101 14 [1,4,11,12,0,3,6,13,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x1931491e3148),(1,p 0x1929491e3148)] ?_
  decide +kernel

theorem step379679 : Forces 13 101 14 [1,4,11,12,0,3,6,0,7,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step307176 : Forces 13 101 13 [1,4,11,12,0,3,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step379676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379677⟩, True.intro⟩, True.intro⟩, step379678⟩, True.intro⟩, step379679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307177 : Forces 13 101 13 [1,4,11,0,12,3,6,0,7,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step379680 : Forces 13 101 14 [1,4,11,0,0,3,6,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step379681 : Forces 13 101 14 [1,4,11,13,0,3,6,12,7,0,8,2] [] Required := by
  refine collision 1 4 5 9 28 ?_
  decide +kernel

theorem step379682 : Forces 13 101 14 [1,4,11,0,13,3,6,12,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step379683 : Forces 13 101 14 [1,4,11,0,0,3,6,12,7,13,8,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step307178 : Forces 13 101 13 [1,4,11,0,0,3,6,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step379680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379681⟩, step379682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379684 : Forces 13 101 14 [1,4,11,0,0,3,6,0,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step379685 : Forces 13 101 14 [1,4,11,13,0,3,6,0,7,12,8,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step379686 : Forces 13 101 14 [1,4,11,0,13,3,6,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step379687 : Forces 13 101 14 [1,4,11,0,0,3,6,13,7,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step307179 : Forces 13 101 13 [1,4,11,0,0,3,6,0,7,12,8,2] [] Required := by
  refine splitGap ?_ step379684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379685⟩, step379686⟩, True.intro⟩, True.intro⟩, step379687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214585 : Forces 13 101 12 [1,4,11,0,0,3,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step307175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step307176⟩, step307177⟩, True.intro⟩, True.intro⟩, step307178⟩, True.intro⟩, step307179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307180 : Forces 13 101 13 [1,4,0,11,0,3,6,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step379688 : Forces 13 101 14 [1,4,12,11,0,3,6,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step379689 : Forces 13 101 14 [1,4,12,11,13,3,6,0,7,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step379690 : Forces 13 101 14 [1,4,12,11,0,3,6,13,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x1931491e3148),(1,p 0x1929491e3148)] ?_
  decide +kernel

theorem step379691 : Forces 13 101 14 [1,4,12,11,0,3,6,0,7,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step307181 : Forces 13 101 13 [1,4,12,11,0,3,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step379688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379689⟩, True.intro⟩, True.intro⟩, step379690⟩, True.intro⟩, step379691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379692 : Forces 13 101 14 [1,4,0,11,12,3,6,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step419759 : Forces 13 101 15 [1,4,13,11,12,3,6,0,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step419760 : Forces 13 101 15 [1,4,13,11,12,3,6,14,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step419761 : Forces 13 101 15 [1,4,13,11,12,3,6,0,7,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step379693 : Forces 13 101 14 [1,4,13,11,12,3,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step419759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419760⟩, True.intro⟩, step419761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379694 : Forces 13 101 14 [1,4,0,11,12,3,6,13,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step379695 : Forces 13 101 14 [1,4,0,11,12,3,6,0,7,13,8,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step307182 : Forces 13 101 13 [1,4,0,11,12,3,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step379692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379694⟩, True.intro⟩, step379695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307183 : Forces 13 101 13 [1,4,0,11,0,3,6,12,7,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step379696 : Forces 13 101 14 [1,4,0,11,0,3,6,0,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379697 : Forces 13 101 14 [1,4,13,11,0,3,6,0,7,12,8,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step379698 : Forces 13 101 14 [1,4,0,11,13,3,6,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step379699 : Forces 13 101 14 [1,4,0,11,0,3,6,13,7,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step307184 : Forces 13 101 13 [1,4,0,11,0,3,6,0,7,12,8,2] [] Required := by
  refine splitGap ?_ step379696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379697⟩, True.intro⟩, step379698⟩, True.intro⟩, True.intro⟩, step379699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214586 : Forces 13 101 12 [1,4,0,11,0,3,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step307180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307181⟩, True.intro⟩, step307182⟩, True.intro⟩, True.intro⟩, step307183⟩, True.intro⟩, step307184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307185 : Forces 13 101 13 [1,4,0,0,11,3,6,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step379700 : Forces 13 101 14 [1,4,12,0,11,3,6,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step439150 : Forces 13 101 16 [1,4,12,13,11,3,6,0,7,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439151 : Forces 13 101 16 [1,4,12,13,11,3,6,15,7,0,8,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step439152 : Forces 13 101 16 [1,4,12,13,11,3,6,0,7,15,8,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step419762 : Forces 13 101 15 [1,4,12,13,11,3,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step439150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439151⟩, True.intro⟩, step439152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379701 : Forces 13 101 14 [1,4,12,13,11,3,6,0,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step419762
  decide +kernel

theorem step379702 : Forces 13 101 14 [1,4,12,0,11,3,6,13,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step379703 : Forces 13 101 14 [1,4,12,0,11,3,6,0,7,13,8,2] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step307186 : Forces 13 101 13 [1,4,12,0,11,3,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step379700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379702⟩, True.intro⟩, step379703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379704 : Forces 13 101 14 [1,4,0,12,11,3,6,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step439153 : Forces 13 101 16 [1,4,13,12,11,3,6,0,7,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439154 : Forces 13 101 16 [1,4,13,12,11,3,6,15,7,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x326292)] ?_
  decide +kernel

theorem step439155 : Forces 13 101 16 [1,4,13,12,11,3,6,0,7,15,8,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step419763 : Forces 13 101 15 [1,4,13,12,11,3,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step439153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439154⟩, True.intro⟩, step439155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379705 : Forces 13 101 14 [1,4,13,12,11,3,6,0,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step419763
  decide +kernel

theorem step379706 : Forces 13 101 14 [1,4,0,12,11,3,6,13,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step379707 : Forces 13 101 14 [1,4,0,12,11,3,6,0,7,13,8,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step307187 : Forces 13 101 13 [1,4,0,12,11,3,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step379704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379706⟩, True.intro⟩, step379707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307188 : Forces 13 101 13 [1,4,0,0,11,3,6,12,7,0,8,2] [] Required := by
  refine priced 9999 [(1333,p 0x19314914a40f24418820c2),(667,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step307189 : Forces 13 101 13 [1,4,0,0,11,3,6,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step214587 : Forces 13 101 12 [1,4,0,0,11,3,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step307185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307186⟩, step307187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307188⟩, True.intro⟩, step307189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214588 : Forces 13 101 12 [1,4,0,0,0,3,6,11,7,0,8,2] [] Required := by
  refine priced 10002 [(952,p 0x64c524529044f24418820c2),(477,p 0x3262923cd24418820c2),(476,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step307190 : Forces 13 101 13 [1,4,0,0,0,3,6,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step379708 : Forces 13 101 14 [1,4,12,0,0,3,6,0,7,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step419764 : Forces 13 101 15 [1,4,12,13,0,3,6,0,7,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x1925071283111ca40a51852882942),(1,p 0x264a0e21061e3148),(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step419765 : Forces 13 101 15 [1,4,12,13,14,3,6,0,7,11,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step419766 : Forces 13 101 15 [1,4,12,13,0,3,6,14,7,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step379709 : Forces 13 101 14 [1,4,12,13,0,3,6,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step419764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419765⟩, True.intro⟩, True.intro⟩, step419766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379710 : Forces 13 101 14 [1,4,12,0,13,3,6,0,7,11,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step379711 : Forces 13 101 14 [1,4,12,0,0,3,6,13,7,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step307191 : Forces 13 101 13 [1,4,12,0,0,3,6,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step379708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379709⟩, step379710⟩, True.intro⟩, True.intro⟩, step379711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379712 : Forces 13 101 14 [1,4,0,12,0,3,6,0,7,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379713 : Forces 13 101 14 [1,4,13,12,0,3,6,0,7,11,8,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step379714 : Forces 13 101 14 [1,4,0,12,13,3,6,0,7,11,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step379715 : Forces 13 101 14 [1,4,0,12,0,3,6,13,7,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step307192 : Forces 13 101 13 [1,4,0,12,0,3,6,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step379712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379713⟩, True.intro⟩, step379714⟩, True.intro⟩, True.intro⟩, step379715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307193 : Forces 13 101 13 [1,4,0,0,12,3,6,0,7,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step307194 : Forces 13 101 13 [1,4,0,0,0,3,6,12,7,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step214589 : Forces 13 101 12 [1,4,0,0,0,3,6,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step307190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307191⟩, step307192⟩, step307193⟩, True.intro⟩, True.intro⟩, step307194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137748 : Forces 13 101 11 [1,4,0,0,0,3,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step214584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214585⟩, step214586⟩, step214587⟩, True.intro⟩, True.intro⟩, step214588⟩, True.intro⟩, step214589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77481 : Forces 13 101 10 [1,4,0,0,0,3,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137748
  decide +kernel

theorem step36710 : Forces 13 101 9 [1,4,0,0,0,3,6,0,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step77481
  decide +kernel

theorem step16441 : Forces 13 101 8 [1,4,0,0,0,3,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step36704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36705⟩, step36706⟩, step36707⟩, True.intro⟩, True.intro⟩, step36708⟩, True.intro⟩, step36709⟩, step36710⟩, True.intro⟩
  decide +kernel

theorem step36711 : Forces 13 101 9 [1,4,0,0,0,3,6,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step137749 : Forces 13 101 11 [1,4,8,0,0,3,6,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step137750 : Forces 13 101 11 [1,4,8,10,0,3,6,0,0,7,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8aa6420e21061e2948)] ?_
  decide +kernel

theorem step137751 : Forces 13 101 11 [1,4,8,0,10,3,6,0,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step137752 : Forces 13 101 11 [1,4,8,0,0,3,6,10,0,7,0,2] [] Required := by
  refine priced 10002 [(278,p 0x3262d464c4a0624e31262a89041872083902),(151,p 0xc98b51525281e68841842082102),(657,p 0xc98b51525281e48841842082102),(202,p 0xc98b51525281a48841842082102),(656,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step214590 : Forces 13 101 12 [1,4,8,0,0,3,6,0,10,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step214591 : Forces 13 101 12 [1,4,8,11,0,3,6,0,10,7,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x19316a26420e21061e3148),(833,p 0x64c5a89908388418314a)] ?_
  decide +kernel

theorem step214592 : Forces 13 101 12 [1,4,8,0,11,3,6,0,10,7,0,2] [] Required := by
  refine priced 20 [(1,p 0x19316a18b499290714830941478e41872083902),(4,p 0xc96b5084202108),(3,p 0x4210)] ?_
  decide +kernel

theorem step214593 : Forces 13 101 12 [1,4,8,0,0,3,6,11,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step214594 : Forces 13 101 12 [1,4,8,0,0,3,6,0,10,7,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step137753 : Forces 13 101 11 [1,4,8,0,0,3,6,0,10,7,0,2] [] Required := by
  refine splitGap ?_ step214590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214591⟩, step214592⟩, True.intro⟩, True.intro⟩, step214593⟩, True.intro⟩, True.intro⟩, step214594⟩, True.intro⟩
  decide +kernel

theorem step137754 : Forces 13 101 11 [1,4,8,0,0,3,6,0,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step77482 : Forces 13 101 10 [1,4,8,0,0,3,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step137749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137750⟩, step137751⟩, True.intro⟩, True.intro⟩, step137752⟩, step137753⟩, True.intro⟩, step137754⟩, True.intro⟩
  decide +kernel

theorem step36712 : Forces 13 101 9 [1,4,8,0,0,3,6,0,0,7,0,2] [] Required := by
  refine advance 5 7 ?_ step77482
  decide +kernel

theorem step137755 : Forces 13 101 11 [1,4,0,8,0,3,6,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step137756 : Forces 13 101 11 [1,4,10,8,0,3,6,0,0,7,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x64c5a8aa6420e21061e3148),(833,p 0x19316a2a9908388418314a)] ?_
  decide +kernel

theorem step137757 : Forces 13 101 11 [1,4,0,8,10,3,6,0,0,7,0,2] [] Required := by
  refine priced 4998 [(86,p 0x3262d4659310718830a4144a0844718838c2),(431,p 0xc98b5194c941c420c24418820c2),(259,p 0xc98b5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step214595 : Forces 13 101 12 [1,4,0,8,0,3,6,10,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step214596 : Forces 13 101 12 [1,4,11,8,0,3,6,10,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step214597 : Forces 13 101 12 [1,4,0,8,11,3,6,10,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step214598 : Forces 13 101 12 [1,4,0,8,0,3,6,10,11,7,0,2] [] Required := by
  refine priced 10002 [(441,p 0x64c5a862d2316826394834618820c2),(147,p 0x64c5a862d231681e314824418820c2),(687,p 0x3262d431691e314824418820c2),(49,p 0x3262d431691e31481c318818c2),(147,p 0xc5ac314a1c318818c2)] ?_
  decide +kernel

theorem step307195 : Forces 13 101 13 [1,4,0,8,0,3,6,10,0,7,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step307196 : Forces 13 101 13 [1,4,12,8,0,3,6,10,0,7,11,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step307197 : Forces 13 101 13 [1,4,0,8,12,3,6,10,0,7,11,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step307198 : Forces 13 101 13 [1,4,0,8,0,3,6,10,12,7,11,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step214599 : Forces 13 101 12 [1,4,0,8,0,3,6,10,0,7,11,2] [] Required := by
  refine splitGap ?_ step307195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307196⟩, True.intro⟩, step307197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137758 : Forces 13 101 11 [1,4,0,8,0,3,6,10,0,7,0,2] [] Required := by
  refine splitGap ?_ step214595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214596⟩, True.intro⟩, step214597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214598⟩, True.intro⟩, step214599⟩, True.intro⟩
  decide +kernel

theorem step137759 : Forces 13 101 11 [1,4,0,8,0,3,6,0,10,7,0,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262d431692a4a0e25061e394824418820c2),(556,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step214600 : Forces 13 101 12 [1,4,0,8,0,3,6,0,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step214601 : Forces 13 101 12 [1,4,11,8,0,3,6,0,0,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step214602 : Forces 13 101 12 [1,4,0,8,11,3,6,0,0,7,10,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step214603 : Forces 13 101 12 [1,4,0,8,0,3,6,11,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step214604 : Forces 13 101 12 [1,4,0,8,0,3,6,0,11,7,10,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step137760 : Forces 13 101 11 [1,4,0,8,0,3,6,0,0,7,10,2] [] Required := by
  refine splitGap ?_ step214600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214601⟩, True.intro⟩, step214602⟩, True.intro⟩, True.intro⟩, step214603⟩, step214604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77483 : Forces 13 101 10 [1,4,0,8,0,3,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step137755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137756⟩, True.intro⟩, step137757⟩, True.intro⟩, True.intro⟩, step137758⟩, step137759⟩, True.intro⟩, step137760⟩, True.intro⟩
  decide +kernel

theorem step36713 : Forces 13 101 9 [1,4,0,8,0,3,6,0,0,7,0,2] [] Required := by
  refine advance 5 7 ?_ step77483
  decide +kernel

theorem step36714 : Forces 13 101 9 [1,4,0,0,8,3,6,0,0,7,0,2] [] Required := by
  refine priced 100 [(3,p 0x64c5a8cb2620e29061482913c718838c2),(1,p 0x64c5a8cb2620e29061482913c618830c2),(4,p 0x19316a2e990838d1c318818c2),(2,p 0x19316a2a890838d1c318818c2),(8,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step137761 : Forces 13 101 11 [1,4,0,0,0,3,6,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step137762 : Forces 13 101 11 [1,4,10,0,0,3,6,8,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step214605 : Forces 13 101 12 [1,4,0,10,0,3,6,8,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step214606 : Forces 13 101 12 [1,4,11,10,0,3,6,8,0,7,0,2] [] Required := by
  refine priced 10002 [(938,p 0x3262d454a4a04a4e2526223948),(312,p 0xc98b51525281a2948),(937,p 0x3262d45494a0314a),(313,p 0x3262d44c94a0314a)] ?_
  decide +kernel

theorem step214607 : Forces 13 101 12 [1,4,0,10,11,3,6,8,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step214608 : Forces 13 101 12 [1,4,0,10,0,3,6,8,11,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step307199 : Forces 13 101 13 [1,4,0,10,0,3,6,8,0,7,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step307200 : Forces 13 101 13 [1,4,12,10,0,3,6,8,0,7,11,2] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step307201 : Forces 13 101 13 [1,4,0,10,12,3,6,8,0,7,11,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a501c318818c2)] ?_
  decide +kernel

theorem step307202 : Forces 13 101 13 [1,4,0,10,0,3,6,8,12,7,11,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step214609 : Forces 13 101 12 [1,4,0,10,0,3,6,8,0,7,11,2] [] Required := by
  refine splitGap ?_ step307199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307200⟩, True.intro⟩, step307201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137763 : Forces 13 101 11 [1,4,0,10,0,3,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step214605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214606⟩, True.intro⟩, step214607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214608⟩, True.intro⟩, step214609⟩, True.intro⟩
  decide +kernel

theorem step137764 : Forces 13 101 11 [1,4,0,0,10,3,6,8,0,7,0,2] [] Required := by
  refine priced 10008 [(75,p 0x3262d464c4a0624e29261492913c718838c2),(149,p 0x3262d464c4a0624e29261492913c618830c2),(75,p 0x3262d464c4a0524e29261492913c618830c2),(1791,p 0x64c5a8a92940d1c318818c2)] ?_
  decide +kernel

theorem step137765 : Forces 13 101 11 [1,4,0,0,0,3,6,8,10,7,0,2] [] Required := by
  refine collision 5 8 8 10 17 ?_
  decide +kernel

theorem step137766 : Forces 13 101 11 [1,4,0,0,0,3,6,8,0,7,10,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step77484 : Forces 13 101 10 [1,4,0,0,0,3,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step137761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137762⟩, step137763⟩, step137764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137765⟩, True.intro⟩, step137766⟩, True.intro⟩
  decide +kernel

theorem step36715 : Forces 13 101 9 [1,4,0,0,0,3,6,8,0,7,0,2] [] Required := by
  refine advance 5 7 ?_ step77484
  decide +kernel

theorem step137767 : Forces 13 101 11 [1,4,0,0,0,3,6,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step137768 : Forces 13 101 11 [1,4,10,0,0,3,6,0,8,7,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step137769 : Forces 13 101 11 [1,4,0,10,0,3,6,0,8,7,0,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262d431692a4a0e25061e394824418820c2),(556,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step214610 : Forces 13 101 12 [1,4,0,0,10,3,6,0,8,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step214611 : Forces 13 101 12 [1,4,11,0,10,3,6,0,8,7,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step214612 : Forces 13 101 12 [1,4,0,11,10,3,6,0,8,7,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254941c4a0c24418820c2),(834,p 0x64c5a862d24c941c420c24418820c2)] ?_
  decide +kernel

theorem step214613 : Forces 13 101 12 [1,4,0,0,10,3,6,11,8,7,0,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step214614 : Forces 13 101 12 [1,4,0,0,10,3,6,0,8,7,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step137770 : Forces 13 101 11 [1,4,0,0,10,3,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step214610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214611⟩, step214612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214613⟩, True.intro⟩, True.intro⟩, step214614⟩, True.intro⟩
  decide +kernel

theorem step137771 : Forces 13 101 11 [1,4,0,0,0,3,6,10,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step214615 : Forces 13 101 12 [1,4,0,0,0,3,6,0,8,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step214616 : Forces 13 101 12 [1,4,11,0,0,3,6,0,8,7,10,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step214617 : Forces 13 101 12 [1,4,0,11,0,3,6,0,8,7,10,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step214618 : Forces 13 101 12 [1,4,0,0,11,3,6,0,8,7,10,2] [] Required := by
  refine priced 4 [(1,p 0x13210710830d24318818c2)] ?_
  decide +kernel

theorem step214619 : Forces 13 101 12 [1,4,0,0,0,3,6,11,8,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step137772 : Forces 13 101 11 [1,4,0,0,0,3,6,0,8,7,10,2] [] Required := by
  refine splitGap ?_ step214615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214616⟩, step214617⟩, step214618⟩, True.intro⟩, True.intro⟩, step214619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77485 : Forces 13 101 10 [1,4,0,0,0,3,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step137767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137768⟩, step137769⟩, step137770⟩, True.intro⟩, True.intro⟩, step137771⟩, True.intro⟩, True.intro⟩, step137772⟩, True.intro⟩
  decide +kernel

theorem step36716 : Forces 13 101 9 [1,4,0,0,0,3,6,0,8,7,0,2] [] Required := by
  refine advance 5 7 ?_ step77485
  decide +kernel

theorem step214620 : Forces 13 101 12 [1,4,0,0,0,3,6,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step214621 : Forces 13 101 12 [1,4,11,0,0,3,6,0,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step307203 : Forces 13 101 13 [1,4,0,11,0,3,6,0,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step307204 : Forces 13 101 13 [1,4,12,11,0,3,6,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307205 : Forces 13 101 13 [1,4,0,11,12,3,6,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step379716 : Forces 13 101 14 [1,4,0,11,0,3,6,12,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step379717 : Forces 13 101 14 [1,4,13,11,0,3,6,12,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step419767 : Forces 13 101 15 [1,4,0,11,13,3,6,12,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step419768 : Forces 13 101 15 [1,4,14,11,13,3,6,12,0,7,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step419769 : Forces 13 101 15 [1,4,0,11,13,3,6,12,14,7,8,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step379718 : Forces 13 101 14 [1,4,0,11,13,3,6,12,0,7,8,2] [] Required := by
  refine splitGap ?_ step419767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419770 : Forces 13 101 15 [1,4,0,11,0,3,6,12,13,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step419771 : Forces 13 101 15 [1,4,14,11,0,3,6,12,13,7,8,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step419772 : Forces 13 101 15 [1,4,0,11,14,3,6,12,13,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step379719 : Forces 13 101 14 [1,4,0,11,0,3,6,12,13,7,8,2] [] Required := by
  refine splitGap ?_ step419770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419771⟩, True.intro⟩, step419772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307206 : Forces 13 101 13 [1,4,0,11,0,3,6,12,0,7,8,2] [] Required := by
  refine splitGap ?_ step379716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379717⟩, True.intro⟩, step379718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379720 : Forces 13 101 14 [1,4,0,11,0,3,6,0,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379721 : Forces 13 101 14 [1,4,13,11,0,3,6,0,12,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step379722 : Forces 13 101 14 [1,4,0,11,13,3,6,0,12,7,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step379723 : Forces 13 101 14 [1,4,0,11,0,3,6,13,12,7,8,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step307207 : Forces 13 101 13 [1,4,0,11,0,3,6,0,12,7,8,2] [] Required := by
  refine splitGap ?_ step379720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379721⟩, True.intro⟩, step379722⟩, True.intro⟩, True.intro⟩, step379723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214622 : Forces 13 101 12 [1,4,0,11,0,3,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step307203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307204⟩, True.intro⟩, step307205⟩, True.intro⟩, True.intro⟩, step307206⟩, step307207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214623 : Forces 13 101 12 [1,4,0,0,11,3,6,0,0,7,8,2] [] Required := by
  refine priced 1 [(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step214624 : Forces 13 101 12 [1,4,0,0,0,3,6,11,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step307208 : Forces 13 101 13 [1,4,0,0,0,3,6,0,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step307209 : Forces 13 101 13 [1,4,12,0,0,3,6,0,11,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step379724 : Forces 13 101 14 [1,4,0,12,0,3,6,0,11,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379725 : Forces 13 101 14 [1,4,13,12,0,3,6,0,11,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step379726 : Forces 13 101 14 [1,4,0,12,13,3,6,0,11,7,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step379727 : Forces 13 101 14 [1,4,0,12,0,3,6,13,11,7,8,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step307210 : Forces 13 101 13 [1,4,0,12,0,3,6,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step379724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379725⟩, True.intro⟩, step379726⟩, True.intro⟩, True.intro⟩, step379727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307211 : Forces 13 101 13 [1,4,0,0,12,3,6,0,11,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step307212 : Forces 13 101 13 [1,4,0,0,0,3,6,12,11,7,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step214625 : Forces 13 101 12 [1,4,0,0,0,3,6,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step307208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307209⟩, step307210⟩, step307211⟩, True.intro⟩, True.intro⟩, step307212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137773 : Forces 13 101 11 [1,4,0,0,0,3,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step214620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214621⟩, step214622⟩, step214623⟩, True.intro⟩, True.intro⟩, step214624⟩, step214625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77486 : Forces 13 101 10 [1,4,0,0,0,3,6,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step137773
  decide +kernel

theorem step36717 : Forces 13 101 9 [1,4,0,0,0,3,6,0,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step77486
  decide +kernel

theorem step16442 : Forces 13 101 8 [1,4,0,0,0,3,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step36711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36712⟩, step36713⟩, step36714⟩, True.intro⟩, True.intro⟩, step36715⟩, step36716⟩, True.intro⟩, step36717⟩, True.intro⟩
  decide +kernel

theorem step16443 : Forces 13 101 8 [1,4,0,0,0,3,6,0,0,0,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step16444 : Forces 13 101 8 [1,4,0,0,0,3,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
