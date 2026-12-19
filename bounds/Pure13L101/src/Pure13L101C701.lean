import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30984 : Forces 13 101 9 [1,0,7,0,0,4,6,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step192072 : Forces 13 101 12 [1,8,7,0,0,4,6,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step280205 : Forces 13 101 13 [1,8,7,11,0,4,6,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step280206 : Forces 13 101 13 [1,8,7,11,12,4,6,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step280207 : Forces 13 101 13 [1,8,7,11,0,4,6,12,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step363906 : Forces 13 101 14 [1,8,7,11,0,4,6,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363907 : Forces 13 101 14 [1,8,7,11,13,4,6,0,12,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step411566 : Forces 13 101 15 [1,8,7,11,0,4,6,13,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step411567 : Forces 13 101 15 [1,8,7,11,14,4,6,13,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step411568 : Forces 13 101 15 [1,8,7,11,0,4,6,13,12,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step363908 : Forces 13 101 14 [1,8,7,11,0,4,6,13,12,0,2,3] [] Required := by
  refine splitGap ?_ step411566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363909 : Forces 13 101 14 [1,8,7,11,0,4,6,0,12,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step280208 : Forces 13 101 13 [1,8,7,11,0,4,6,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step363906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363907⟩, True.intro⟩, True.intro⟩, step363908⟩, True.intro⟩, step363909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280209 : Forces 13 101 13 [1,8,7,11,0,4,6,0,0,12,2,3] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e21061e3148),(1428,p 0x1344841c314a)] ?_
  decide +kernel

theorem step192073 : Forces 13 101 12 [1,8,7,11,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step280205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280206⟩, True.intro⟩, True.intro⟩, step280207⟩, step280208⟩, step280209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192074 : Forces 13 101 12 [1,8,7,0,11,4,6,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step192075 : Forces 13 101 12 [1,8,7,0,0,4,6,11,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x194c94a07922106)] ?_
  decide +kernel

theorem step280210 : Forces 13 101 13 [1,8,7,0,0,4,6,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step363910 : Forces 13 101 14 [1,8,7,12,0,4,6,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step411569 : Forces 13 101 15 [1,8,7,12,13,4,6,0,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411570 : Forces 13 101 15 [1,8,7,12,13,4,6,14,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step411571 : Forces 13 101 15 [1,8,7,12,13,4,6,0,11,14,2,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step363911 : Forces 13 101 14 [1,8,7,12,13,4,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step411569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411570⟩, True.intro⟩, step411571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363912 : Forces 13 101 14 [1,8,7,12,0,4,6,13,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step363913 : Forces 13 101 14 [1,8,7,12,0,4,6,0,11,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step280211 : Forces 13 101 13 [1,8,7,12,0,4,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step363910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363911⟩, True.intro⟩, True.intro⟩, step363912⟩, True.intro⟩, step363913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280212 : Forces 13 101 13 [1,8,7,0,12,4,6,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step363914 : Forces 13 101 14 [1,8,7,0,0,4,6,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step363915 : Forces 13 101 14 [1,8,7,13,0,4,6,12,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step363916 : Forces 13 101 14 [1,8,7,0,13,4,6,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step363917 : Forces 13 101 14 [1,8,7,0,0,4,6,12,11,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step280213 : Forces 13 101 13 [1,8,7,0,0,4,6,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step363914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363915⟩, step363916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280214 : Forces 13 101 13 [1,8,7,0,0,4,6,0,11,12,2,3] [] Required := by
  refine priced 5 [(1,p 0x99083884187922106),(1,p 0x21081a2108)] ?_
  decide +kernel

theorem step192076 : Forces 13 101 12 [1,8,7,0,0,4,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step280210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280211⟩, step280212⟩, True.intro⟩, True.intro⟩, step280213⟩, True.intro⟩, step280214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192077 : Forces 13 101 12 [1,8,7,0,0,4,6,0,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120604 : Forces 13 101 11 [1,8,7,0,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192073⟩, step192074⟩, True.intro⟩, True.intro⟩, step192075⟩, step192076⟩, step192077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65627 : Forces 13 101 10 [1,8,7,0,0,4,6,0,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step120604
  decide +kernel

theorem step30985 : Forces 13 101 9 [1,8,7,0,0,4,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65627
  decide +kernel

theorem step65628 : Forces 13 101 10 [1,0,7,8,0,4,6,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step65629 : Forces 13 101 10 [1,9,7,8,0,4,6,0,0,0,2,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step65630 : Forces 13 101 10 [1,0,7,8,9,4,6,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step65631 : Forces 13 101 10 [1,0,7,8,0,4,6,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step65632 : Forces 13 101 10 [1,0,7,8,0,4,6,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step65633 : Forces 13 101 10 [1,0,7,8,0,4,6,0,0,9,2,3] [] Required := by
  refine priced 9999 [(217,p 0xcb2520e250622394818a3122082),(218,p 0xcb24a0e25061e394818a3122082),(869,p 0xca6420e21061e314814a3122082),(1087,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step30986 : Forces 13 101 9 [1,0,7,8,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65629⟩, True.intro⟩, True.intro⟩, step65630⟩, True.intro⟩, True.intro⟩, step65631⟩, step65632⟩, step65633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65634 : Forces 13 101 10 [1,0,7,0,8,4,6,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step65635 : Forces 13 101 10 [1,9,7,0,8,4,6,0,0,0,2,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step65636 : Forces 13 101 10 [1,0,7,9,8,4,6,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step65637 : Forces 13 101 10 [1,0,7,0,8,4,6,9,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step65638 : Forces 13 101 10 [1,0,7,0,8,4,6,0,9,0,2,3] [] Required := by
  refine priced 10002 [(625,p 0x193149264a0e250610828f1883122082),(208,p 0x193149264a0e250610828d14830e1882),(834,p 0xc98a493250710830d10830e1882),(1041,p 0xa1082)] ?_
  decide +kernel

theorem step65639 : Forces 13 101 10 [1,0,7,0,8,4,6,0,0,9,2,3] [] Required := by
  refine priced 40 [(1,p 0xcb24a0e250612828f1c831a3082),(1,p 0xca64a0e210610828d18830e1882),(5,p 0x5d3210710830d10830e1882),(3,p 0x1321080a1082)] ?_
  decide +kernel

theorem step30987 : Forces 13 101 9 [1,0,7,0,8,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65635⟩, True.intro⟩, step65636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65637⟩, step65638⟩, step65639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30988 : Forces 13 101 9 [1,0,7,0,0,4,6,8,0,0,2,3] [] Required := by
  refine priced 10000 [(294,p 0x32c98940c49c624c4d120831e3882),(98,p 0x32c98940c49c624c4d120831a3082),(588,p 0x194c94a04a4e34910830e1882),(785,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step65640 : Forces 13 101 10 [1,0,7,0,0,4,6,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step65641 : Forces 13 101 10 [1,9,7,0,0,4,6,0,8,0,2,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step65642 : Forces 13 101 10 [1,0,7,9,0,4,6,0,8,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step192078 : Forces 13 101 12 [1,0,7,0,9,4,6,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step192079 : Forces 13 101 12 [1,11,7,0,9,4,6,0,8,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step192080 : Forces 13 101 12 [1,0,7,11,9,4,6,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step192081 : Forces 13 101 12 [1,0,7,0,9,4,6,11,8,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step192082 : Forces 13 101 12 [1,0,7,0,9,4,6,0,8,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120605 : Forces 13 101 11 [1,0,7,0,9,4,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step192078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step192079⟩, True.intro⟩, step192080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192081⟩, True.intro⟩, step192082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65643 : Forces 13 101 10 [1,0,7,0,9,4,6,0,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step120605
  decide +kernel

theorem step65644 : Forces 13 101 10 [1,0,7,0,0,4,6,9,8,0,2,3] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c4d120831a3082),(1022,p 0x629434910830e1882),(114,p 0x529434910830e1882),(454,p 0x10840a1082)] ?_
  decide +kernel

theorem step65645 : Forces 13 101 10 [1,0,7,0,0,4,6,0,8,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step30989 : Forces 13 101 9 [1,0,7,0,0,4,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step65640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65641⟩, True.intro⟩, step65642⟩, step65643⟩, True.intro⟩, True.intro⟩, step65644⟩, True.intro⟩, step65645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30990 : Forces 13 101 9 [1,0,7,0,0,4,6,0,0,8,2,3] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step14130 : Forces 13 101 8 [1,0,7,0,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30985⟩, True.intro⟩, step30986⟩, step30987⟩, True.intro⟩, True.intro⟩, step30988⟩, step30989⟩, step30990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30991 : Forces 13 101 9 [1,0,0,7,0,4,6,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step192083 : Forces 13 101 12 [1,8,0,7,0,4,6,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step280215 : Forces 13 101 13 [1,8,11,7,0,4,6,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step280216 : Forces 13 101 13 [1,8,11,7,12,4,6,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step280217 : Forces 13 101 13 [1,8,11,7,0,4,6,12,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step363918 : Forces 13 101 14 [1,8,11,7,0,4,6,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363919 : Forces 13 101 14 [1,8,11,7,13,4,6,0,12,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step363920 : Forces 13 101 14 [1,8,11,7,0,4,6,13,12,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step363921 : Forces 13 101 14 [1,8,11,7,0,4,6,0,12,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step280218 : Forces 13 101 13 [1,8,11,7,0,4,6,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step363918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363919⟩, True.intro⟩, True.intro⟩, step363920⟩, True.intro⟩, step363921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280219 : Forces 13 101 13 [1,8,11,7,0,4,6,0,0,12,2,3] [] Required := by
  refine priced 10 [(1,p 0xca64a0e21061e3148),(1,p 0xba6420e21061e3148)] ?_
  decide +kernel

theorem step192084 : Forces 13 101 12 [1,8,11,7,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step280215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280216⟩, True.intro⟩, True.intro⟩, step280217⟩, step280218⟩, step280219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192085 : Forces 13 101 12 [1,8,0,7,11,4,6,0,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xcb29928389418420a2c418820c2),(1,p 0x6574c841c420c24318818c2)] ?_
  decide +kernel

theorem step280220 : Forces 13 101 13 [1,8,0,7,0,4,6,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step280221 : Forces 13 101 13 [1,8,12,7,0,4,6,11,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step363922 : Forces 13 101 14 [1,8,0,7,12,4,6,11,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step363923 : Forces 13 101 14 [1,8,13,7,12,4,6,11,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step363924 : Forces 13 101 14 [1,8,0,7,12,4,6,11,13,0,2,3] [] Required := by
  refine priced 10005 [(444,p 0x19314918a40c51c628c44718838c2),(223,p 0x19314918a40c51c628c3c618830c2)] ?_
  decide +kernel

theorem step363925 : Forces 13 101 14 [1,8,0,7,12,4,6,11,0,13,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step280222 : Forces 13 101 13 [1,8,0,7,12,4,6,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step363922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363924⟩, step363925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363926 : Forces 13 101 14 [1,8,0,7,0,4,6,11,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363927 : Forces 13 101 14 [1,8,13,7,0,4,6,11,12,0,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step363928 : Forces 13 101 14 [1,8,0,7,13,4,6,11,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step411572 : Forces 13 101 15 [1,8,0,7,0,4,6,11,12,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step411573 : Forces 13 101 15 [1,8,14,7,0,4,6,11,12,13,2,3] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step411574 : Forces 13 101 15 [1,8,0,7,14,4,6,11,12,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step363929 : Forces 13 101 14 [1,8,0,7,0,4,6,11,12,13,2,3] [] Required := by
  refine splitGap ?_ step411572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411573⟩, True.intro⟩, step411574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280223 : Forces 13 101 13 [1,8,0,7,0,4,6,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step363926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363927⟩, True.intro⟩, step363928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280224 : Forces 13 101 13 [1,8,0,7,0,4,6,11,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step192086 : Forces 13 101 12 [1,8,0,7,0,4,6,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step280220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280221⟩, True.intro⟩, step280222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280223⟩, step280224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280225 : Forces 13 101 13 [1,8,0,7,0,4,6,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step363930 : Forces 13 101 14 [1,8,12,7,0,4,6,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363931 : Forces 13 101 14 [1,8,12,7,13,4,6,0,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step363932 : Forces 13 101 14 [1,8,12,7,0,4,6,13,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step363933 : Forces 13 101 14 [1,8,12,7,0,4,6,0,11,13,2,3] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e3148)] ?_
  decide +kernel

theorem step280226 : Forces 13 101 13 [1,8,12,7,0,4,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step363930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363931⟩, True.intro⟩, True.intro⟩, step363932⟩, True.intro⟩, step363933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363934 : Forces 13 101 14 [1,8,0,7,12,4,6,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363935 : Forces 13 101 14 [1,8,13,7,12,4,6,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step363936 : Forces 13 101 14 [1,8,0,7,12,4,6,13,11,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step363937 : Forces 13 101 14 [1,8,0,7,12,4,6,0,11,13,2,3] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step280227 : Forces 13 101 13 [1,8,0,7,12,4,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step363934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363936⟩, True.intro⟩, step363937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363938 : Forces 13 101 14 [1,8,0,7,0,4,6,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363939 : Forces 13 101 14 [1,8,13,7,0,4,6,12,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step363940 : Forces 13 101 14 [1,8,0,7,13,4,6,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step363941 : Forces 13 101 14 [1,8,0,7,0,4,6,12,11,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step280228 : Forces 13 101 13 [1,8,0,7,0,4,6,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step363938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363939⟩, True.intro⟩, step363940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363942 : Forces 13 101 14 [1,8,0,7,0,4,6,0,11,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step363943 : Forces 13 101 14 [1,8,13,7,0,4,6,0,11,12,2,3] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step363944 : Forces 13 101 14 [1,8,0,7,13,4,6,0,11,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step363945 : Forces 13 101 14 [1,8,0,7,0,4,6,13,11,12,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step280229 : Forces 13 101 13 [1,8,0,7,0,4,6,0,11,12,2,3] [] Required := by
  refine splitGap ?_ step363942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363943⟩, True.intro⟩, step363944⟩, True.intro⟩, True.intro⟩, step363945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192087 : Forces 13 101 12 [1,8,0,7,0,4,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step280225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280226⟩, True.intro⟩, step280227⟩, True.intro⟩, True.intro⟩, step280228⟩, True.intro⟩, step280229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280230 : Forces 13 101 13 [1,8,0,7,0,4,6,0,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step280231 : Forces 13 101 13 [1,8,12,7,0,4,6,0,0,11,2,3] [] Required := by
  refine priced 10 [(1,p 0xca64a0e21061e3148),(1,p 0xba6420e21061e3148),(1,p 0x4210)] ?_
  decide +kernel

theorem step280232 : Forces 13 101 13 [1,8,0,7,12,4,6,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step411575 : Forces 13 101 15 [1,8,0,7,0,4,6,12,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step411576 : Forces 13 101 15 [1,8,14,7,0,4,6,12,0,11,2,3] [] Required := by
  refine collision 1 3 5 8 22 ?_
  decide +kernel

theorem step411577 : Forces 13 101 15 [1,8,0,7,14,4,6,12,0,11,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step435562 : Forces 13 101 16 [1,8,0,7,0,4,6,12,14,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step435563 : Forces 13 101 16 [1,8,15,7,0,4,6,12,14,11,2,3] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step435564 : Forces 13 101 16 [1,8,0,7,15,4,6,12,14,11,2,3] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step411578 : Forces 13 101 15 [1,8,0,7,0,4,6,12,14,11,2,3] [] Required := by
  refine splitGap ?_ step435562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435563⟩, True.intro⟩, step435564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363946 : Forces 13 101 14 [1,8,0,7,0,4,6,12,0,11,2,3] [] Required := by
  refine splitGap ?_ step411575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411576⟩, True.intro⟩, step411577⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280233 : Forces 13 101 13 [1,8,0,7,0,4,6,12,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step363946
  decide +kernel

theorem step411579 : Forces 13 101 15 [1,8,0,7,0,4,6,0,12,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step411580 : Forces 13 101 15 [1,8,14,7,0,4,6,0,12,11,2,3] [] Required := by
  refine collision 0 3 8 10 23 ?_
  decide +kernel

theorem step411581 : Forces 13 101 15 [1,8,0,7,14,4,6,0,12,11,2,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step435565 : Forces 13 101 16 [1,8,0,7,0,4,6,14,12,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step435566 : Forces 13 101 16 [1,8,15,7,0,4,6,14,12,11,2,3] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step435567 : Forces 13 101 16 [1,8,0,7,15,4,6,14,12,11,2,3] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step411582 : Forces 13 101 15 [1,8,0,7,0,4,6,14,12,11,2,3] [] Required := by
  refine splitGap ?_ step435565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435566⟩, True.intro⟩, step435567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363947 : Forces 13 101 14 [1,8,0,7,0,4,6,0,12,11,2,3] [] Required := by
  refine splitGap ?_ step411579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411580⟩, True.intro⟩, step411581⟩, True.intro⟩, True.intro⟩, step411582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280234 : Forces 13 101 13 [1,8,0,7,0,4,6,0,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step363947
  decide +kernel

theorem step192088 : Forces 13 101 12 [1,8,0,7,0,4,6,0,0,11,2,3] [] Required := by
  refine splitGap ?_ step280230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280231⟩, True.intro⟩, step280232⟩, True.intro⟩, True.intro⟩, step280233⟩, step280234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120606 : Forces 13 101 11 [1,8,0,7,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192084⟩, True.intro⟩, step192085⟩, True.intro⟩, True.intro⟩, step192086⟩, step192087⟩, step192088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65646 : Forces 13 101 10 [1,8,0,7,0,4,6,0,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step120606
  decide +kernel

theorem step30992 : Forces 13 101 9 [1,8,0,7,0,4,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65646
  decide +kernel

theorem step65647 : Forces 13 101 10 [1,0,8,7,0,4,6,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step65648 : Forces 13 101 10 [1,9,8,7,0,4,6,0,0,0,2,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step65649 : Forces 13 101 10 [1,0,8,7,9,4,6,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step65650 : Forces 13 101 10 [1,0,8,7,0,4,6,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step65651 : Forces 13 101 10 [1,0,8,7,0,4,6,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step65652 : Forces 13 101 10 [1,0,8,7,0,4,6,0,0,9,2,3] [] Required := by
  refine priced 9999 [(217,p 0xcb2520e250622394818a3122082),(218,p 0xcb24a0e25061e394818a3122082),(869,p 0xca6420e21061e314814a3122082),(1087,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step30993 : Forces 13 101 9 [1,0,8,7,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65648⟩, True.intro⟩, True.intro⟩, step65649⟩, True.intro⟩, True.intro⟩, step65650⟩, step65651⟩, step65652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30994 : Forces 13 101 9 [1,0,0,7,8,4,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step65653 : Forces 13 101 10 [1,0,0,7,0,4,6,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step65654 : Forces 13 101 10 [1,9,0,7,0,4,6,8,0,0,2,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step192089 : Forces 13 101 12 [1,0,9,7,0,4,6,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step363948 : Forces 13 101 14 [1,11,9,7,0,4,6,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step363949 : Forces 13 101 14 [1,11,9,7,13,4,6,8,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step363950 : Forces 13 101 14 [1,11,9,7,0,4,6,8,13,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step363951 : Forces 13 101 14 [1,11,9,7,0,4,6,8,0,13,2,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step280235 : Forces 13 101 13 [1,11,9,7,0,4,6,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step363948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363950⟩, step363951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192090 : Forces 13 101 12 [1,11,9,7,0,4,6,8,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step280235
  decide +kernel

theorem step192091 : Forces 13 101 12 [1,0,9,7,11,4,6,8,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step192092 : Forces 13 101 12 [1,0,9,7,0,4,6,8,11,0,2,3] [] Required := by
  refine priced 10007 [(159,p 0xc98a48c520628e314626494824a3224082),(1270,p 0xc98a48f18a4122082)] ?_
  decide +kernel

theorem step192093 : Forces 13 101 12 [1,0,9,7,0,4,6,8,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step120607 : Forces 13 101 11 [1,0,9,7,0,4,6,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step192089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step192090⟩, True.intro⟩, True.intro⟩, step192091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192092⟩, step192093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65655 : Forces 13 101 10 [1,0,9,7,0,4,6,8,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step120607
  decide +kernel

theorem step65656 : Forces 13 101 10 [1,0,0,7,9,4,6,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step65657 : Forces 13 101 10 [1,0,0,7,0,4,6,8,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step65658 : Forces 13 101 10 [1,0,0,7,0,4,6,8,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30995 : Forces 13 101 9 [1,0,0,7,0,4,6,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step65653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65654⟩, step65655⟩, True.intro⟩, step65656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65657⟩, step65658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30996 : Forces 13 101 9 [1,0,0,7,0,4,6,0,8,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step30997 : Forces 13 101 9 [1,0,0,7,0,4,6,0,0,8,2,3] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step14131 : Forces 13 101 8 [1,0,0,7,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30992⟩, step30993⟩, True.intro⟩, step30994⟩, True.intro⟩, True.intro⟩, step30995⟩, step30996⟩, step30997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30998 : Forces 13 101 9 [1,0,0,0,7,4,6,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c21051e5962882),(1,p 0x32ca64a0e21061a4922082),(1,p 0x194d321071638e1882)] ?_
  decide +kernel

theorem step30999 : Forces 13 101 9 [1,8,0,0,7,4,6,0,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x195d3210710830d24318818c2),(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step31000 : Forces 13 101 9 [1,0,8,0,7,4,6,0,0,0,2,3] [] Required := by
  refine priced 10001 [(303,p 0x32ca64a0e250610828f1883122082),(606,p 0x32ca64a0e210610828d14830e1882),(303,p 0x195d3210710830d10830e1882),(758,p 0x19553210710830d10830e1882),(757,p 0x25290a1082)] ?_
  decide +kernel

theorem step31001 : Forces 13 101 9 [1,0,0,8,7,4,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step31002 : Forces 13 101 9 [1,0,0,0,7,4,6,8,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step31003 : Forces 13 101 9 [1,0,0,0,7,4,6,0,8,0,2,3] [] Required := by
  refine priced 9998 [(769,p 0x32629254941c4a0c21051e6922082),(769,p 0x193149264a0e21061a48e1882),(770,p 0x38a1082)] ?_
  decide +kernel

theorem step31004 : Forces 13 101 9 [1,0,0,0,7,4,6,0,0,8,2,3] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step14132 : Forces 13 101 8 [1,0,0,0,7,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30999⟩, step31000⟩, step31001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31002⟩, step31003⟩, step31004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31005 : Forces 13 101 9 [1,0,0,0,0,4,6,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812938949889e5962882),(1,p 0x32c92940949c79a4922082),(1,p 0x194c94a069638e1882)] ?_
  decide +kernel

theorem step192094 : Forces 13 101 12 [1,8,0,0,0,4,6,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step192095 : Forces 13 101 12 [1,8,11,0,0,4,6,7,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x194c94a07922106)] ?_
  decide +kernel

theorem step280236 : Forces 13 101 13 [1,8,0,11,0,4,6,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step280237 : Forces 13 101 13 [1,8,12,11,0,4,6,7,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0xca64a5025271e2948),(1666,p 0x194c94a0314a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step280238 : Forces 13 101 13 [1,8,0,11,12,4,6,7,0,0,2,3] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a4844718838c2),(1041,p 0xca64a501c318818c2),(209,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step280239 : Forces 13 101 13 [1,8,0,11,0,4,6,7,12,0,2,3] [] Required := by
  refine priced 10005 [(533,p 0xc98a48c520628e31462641483c618830c2),(134,p 0xc98a48c520628e314626414834418820c2),(2000,p 0x18c6)] ?_
  decide +kernel

theorem step280240 : Forces 13 101 13 [1,8,0,11,0,4,6,7,0,12,2,3] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step192096 : Forces 13 101 12 [1,8,0,11,0,4,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step280236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280237⟩, True.intro⟩, step280238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280239⟩, step280240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192097 : Forces 13 101 12 [1,8,0,0,11,4,6,7,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step192098 : Forces 13 101 12 [1,8,0,0,0,4,6,7,11,0,2,3] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c628c4d13c518828c2),(2,p 0x325a923cb24318818c2),(3,p 0x59218c6),(3,p 0x1218c6)] ?_
  decide +kernel

theorem step192099 : Forces 13 101 12 [1,8,0,0,0,4,6,7,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step120608 : Forces 13 101 11 [1,8,0,0,0,4,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step192094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192095⟩, step192096⟩, step192097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192098⟩, step192099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65659 : Forces 13 101 10 [1,8,0,0,0,4,6,7,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step120608
  decide +kernel

theorem step31006 : Forces 13 101 9 [1,8,0,0,0,4,6,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65659
  decide +kernel

theorem step31007 : Forces 13 101 9 [1,0,8,0,0,4,6,7,0,0,2,3] [] Required := by
  refine priced 10000 [(294,p 0x32c98940c49c624c4d120831e3882),(98,p 0x32c98940c49c624c4d120831a3082),(588,p 0x194c94a04a4e34910830e1882),(785,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step65660 : Forces 13 101 10 [1,0,0,8,0,4,6,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step65661 : Forces 13 101 10 [1,9,0,8,0,4,6,7,0,0,2,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step65662 : Forces 13 101 10 [1,0,9,8,0,4,6,7,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step65663 : Forces 13 101 10 [1,0,0,8,9,4,6,7,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step65664 : Forces 13 101 10 [1,0,0,8,0,4,6,7,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step65665 : Forces 13 101 10 [1,0,0,8,0,4,6,7,0,9,2,3] [] Required := by
  refine priced 10005 [(556,p 0xc98940b49c4a4c4482906922082),(1111,p 0x4a522c529048a1082),(1111,p 0x12948529448a1082),(1111,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step31008 : Forces 13 101 9 [1,0,0,8,0,4,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step65660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65661⟩, step65662⟩, True.intro⟩, step65663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65664⟩, step65665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31009 : Forces 13 101 9 [1,0,0,0,8,4,6,7,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step31010 : Forces 13 101 9 [1,0,0,0,0,4,6,7,8,0,2,3] [] Required := by
  refine priced 9998 [(38,p 0x326292314818a38c518ca699e3882),(385,p 0x64c52489a4922082),(846,p 0x64c52479a4922082),(385,p 0x64b52479a48e1882),(308,p 0x69238a1082)] ?_
  decide +kernel

theorem step31011 : Forces 13 101 9 [1,0,0,0,0,4,6,7,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step14133 : Forces 13 101 8 [1,0,0,0,0,4,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step31005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31006⟩, step31007⟩, step31008⟩, step31009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31010⟩, step31011⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
