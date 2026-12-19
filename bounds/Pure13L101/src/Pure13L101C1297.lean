import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38030 : Forces 13 101 9 [1,0,4,0,0,6,3,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step38031 : Forces 13 101 9 [1,8,4,0,0,6,3,0,0,0,5,2] [] Required := by
  refine collision 0 2 5 7 9 ?_
  decide +kernel

theorem step38032 : Forces 13 101 9 [1,0,4,8,0,6,3,0,0,0,5,2] [] Required := by
  refine priced 10000 [(909,p 0x32caa4a0e25061e394818a3122082),(227,p 0x32ca64a0e21061e314814a3122082),(228,p 0x19553250710830f14a4122082),(454,p 0x65344841c420c14a50e1882)] ?_
  decide +kernel

theorem step38033 : Forces 13 101 9 [1,0,4,0,8,6,3,0,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x32ca64a0e250610828f1883122082),(834,p 0x19553210710830910830e1882),(416,p 0xcaa890838910830e1882),(834,p 0x4a52)] ?_
  decide +kernel

theorem step38034 : Forces 13 101 9 [1,0,4,0,0,6,3,8,0,0,5,2] [] Required := by
  refine priced 10005 [(417,p 0x32c98940c49c624c4d120831a3082),(833,p 0xca64a5034910830e1882),(625,p 0xba64a5034910830e1882)] ?_
  decide +kernel

theorem step140452 : Forces 13 101 11 [1,0,4,0,0,6,3,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step311258 : Forces 13 101 13 [1,10,4,0,0,6,3,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step311259 : Forces 13 101 13 [1,10,4,12,0,6,3,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3c62903146),(556,p 0x193149264a0e25061e2948)] ?_
  decide +kernel

theorem step382607 : Forces 13 101 14 [1,10,4,0,12,6,3,0,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step382608 : Forces 13 101 14 [1,10,4,13,12,6,3,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step382609 : Forces 13 101 14 [1,10,4,0,12,6,3,13,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step382610 : Forces 13 101 14 [1,10,4,0,12,6,3,0,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step311260 : Forces 13 101 13 [1,10,4,0,12,6,3,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step382607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382609⟩, True.intro⟩, step382610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311261 : Forces 13 101 13 [1,10,4,0,0,6,3,12,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step311262 : Forces 13 101 13 [1,10,4,0,0,6,3,0,8,12,5,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e58841842082102)] ?_
  decide +kernel

theorem step218119 : Forces 13 101 12 [1,10,4,0,0,6,3,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step311258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311259⟩, step311260⟩, True.intro⟩, True.intro⟩, step311261⟩, True.intro⟩, step311262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140453 : Forces 13 101 11 [1,10,4,0,0,6,3,0,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step218119
  decide +kernel

theorem step140454 : Forces 13 101 11 [1,0,4,10,0,6,3,0,8,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step218120 : Forces 13 101 12 [1,0,4,0,10,6,3,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step218121 : Forces 13 101 12 [1,11,4,0,10,6,3,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step218122 : Forces 13 101 12 [1,0,4,11,10,6,3,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step218123 : Forces 13 101 12 [1,0,4,0,10,6,3,11,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step218124 : Forces 13 101 12 [1,0,4,0,10,6,3,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step140455 : Forces 13 101 11 [1,0,4,0,10,6,3,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step218120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step218121⟩, True.intro⟩, step218122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218123⟩, True.intro⟩, step218124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140456 : Forces 13 101 11 [1,0,4,0,0,6,3,10,8,0,5,2] [] Required := by
  refine priced 10007 [(233,p 0x19314918a40c51c628c55320831e3882),(814,p 0x3262923cd1083122082),(348,p 0x3252923c910830e1882)] ?_
  decide +kernel

theorem step140457 : Forces 13 101 11 [1,0,4,0,0,6,3,0,8,10,5,2] [] Required := by
  refine priced 50 [(2,p 0x54941c4a0c3cf1883122082),(3,p 0x4c941c420c3cd1083122082),(1,p 0x4c941c420c3cb10830e1882),(3,p 0x4c841c420c3cb10830e1882),(1,p 0x4c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step79889 : Forces 13 101 10 [1,0,4,0,0,6,3,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step140452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140453⟩, True.intro⟩, step140454⟩, step140455⟩, True.intro⟩, True.intro⟩, step140456⟩, True.intro⟩, step140457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38035 : Forces 13 101 9 [1,0,4,0,0,6,3,0,8,0,5,2] [] Required := by
  refine advance 5 7 ?_ step79889
  decide +kernel

theorem step140458 : Forces 13 101 11 [1,0,4,0,0,6,3,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step140459 : Forces 13 101 11 [1,10,4,0,0,6,3,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step140460 : Forces 13 101 11 [1,0,4,10,0,6,3,0,0,8,5,2] [] Required := by
  refine priced 10000 [(102,p 0xcb2620e310626414820a31e3882),(102,p 0xcb2620e2d062241481ca3162882),(918,p 0xca64a0e21061e314814a3122082),(613,p 0x1544841c420c18a50e1882)] ?_
  decide +kernel

theorem step140461 : Forces 13 101 11 [1,0,4,0,10,6,3,0,0,8,5,2] [] Required := by
  refine priced 9998 [(256,p 0xcb2620e31061482911c83162882),(385,p 0xca64a0e210610828f1c83122082),(1410,p 0x2a890838910830e1882)] ?_
  decide +kernel

theorem step140462 : Forces 13 101 11 [1,0,4,0,0,6,3,10,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step140463 : Forces 13 101 11 [1,0,4,0,0,6,3,0,10,8,5,2] [] Required := by
  refine priced 50 [(2,p 0x54941c4a0c3cf1883122082),(3,p 0x4c941c420c3cd1083122082),(1,p 0x4c941c420c3cb10830e1882),(3,p 0x4c841c420c3cb10830e1882),(1,p 0x4c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step79890 : Forces 13 101 10 [1,0,4,0,0,6,3,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step140458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140459⟩, True.intro⟩, step140460⟩, step140461⟩, True.intro⟩, True.intro⟩, step140462⟩, step140463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38036 : Forces 13 101 9 [1,0,4,0,0,6,3,0,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step79890
  decide +kernel

theorem step17066 : Forces 13 101 8 [1,0,4,0,0,6,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step38030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38031⟩, True.intro⟩, step38032⟩, step38033⟩, True.intro⟩, True.intro⟩, step38034⟩, step38035⟩, step38036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7862 : Forces 13 101 7 [1,0,4,0,0,6,3,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17066
  decide +kernel

theorem step38037 : Forces 13 101 9 [1,0,4,0,0,0,3,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step38038 : Forces 13 101 9 [1,8,4,0,0,0,3,6,0,0,5,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step38039 : Forces 13 101 9 [1,0,4,8,0,0,3,6,0,0,5,2] [] Required := by
  refine priced 10005 [(242,p 0x32c98940c49c9a2414820a3162882),(81,p 0x32c98940c49c9a239481ca3162882),(242,p 0x32c98940b49c9a239481ca3162882),(282,p 0x32a92940949c89a294814a3122082),(161,p 0x32a92940949c896294814a3122082),(282,p 0x194c94a04a4e44b14a4122082),(283,p 0x324a5244b14a40e1882)] ?_
  decide +kernel

theorem step140464 : Forces 13 101 11 [1,0,4,0,8,0,3,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step311263 : Forces 13 101 13 [1,10,4,0,8,0,3,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step311264 : Forces 13 101 13 [1,10,4,12,8,0,3,6,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xcaa4a50252722318a)] ?_
  decide +kernel

theorem step311265 : Forces 13 101 13 [1,10,4,0,8,12,3,6,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step382611 : Forces 13 101 14 [1,10,4,0,8,0,3,6,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step382612 : Forces 13 101 14 [1,10,4,13,8,0,3,6,12,0,5,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step382613 : Forces 13 101 14 [1,10,4,0,8,13,3,6,12,0,5,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step382614 : Forces 13 101 14 [1,10,4,0,8,0,3,6,12,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step311266 : Forces 13 101 13 [1,10,4,0,8,0,3,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step382611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382612⟩, True.intro⟩, step382613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382615 : Forces 13 101 14 [1,10,4,0,8,0,3,6,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step382616 : Forces 13 101 14 [1,10,4,13,8,0,3,6,0,12,5,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step382617 : Forces 13 101 14 [1,10,4,0,8,13,3,6,0,12,5,2] [] Required := by
  refine priced 2 [(1,p 0x2529122106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step382618 : Forces 13 101 14 [1,10,4,0,8,0,3,6,13,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step311267 : Forces 13 101 13 [1,10,4,0,8,0,3,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step382615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382616⟩, True.intro⟩, step382617⟩, True.intro⟩, True.intro⟩, step382618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218125 : Forces 13 101 12 [1,10,4,0,8,0,3,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step311263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311264⟩, True.intro⟩, step311265⟩, True.intro⟩, True.intro⟩, step311266⟩, step311267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140465 : Forces 13 101 11 [1,10,4,0,8,0,3,6,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step218125
  decide +kernel

theorem step140466 : Forces 13 101 11 [1,0,4,10,8,0,3,6,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x1964c4a0624e4c831441881cc3162882),(833,p 0x65525281293911cc5122082),(417,p 0x194c94a04a4e1cc60e1882)] ?_
  decide +kernel

theorem step140467 : Forces 13 101 11 [1,0,4,0,8,10,3,6,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step140468 : Forces 13 101 11 [1,0,4,0,8,0,3,6,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step218126 : Forces 13 101 12 [1,0,4,0,8,0,3,6,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step218127 : Forces 13 101 12 [1,11,4,0,8,0,3,6,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step218128 : Forces 13 101 12 [1,0,4,11,8,0,3,6,0,10,5,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step218129 : Forces 13 101 12 [1,0,4,0,8,11,3,6,0,10,5,2] [] Required := by
  refine priced 10004 [(395,p 0x64c4a0624e31261492912083162882),(526,p 0x992940b14830e1882),(658,p 0x264a5014840e1882),(526,p 0x4a5214840e1882)] ?_
  decide +kernel

theorem step218130 : Forces 13 101 12 [1,0,4,0,8,0,3,6,11,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step140469 : Forces 13 101 11 [1,0,4,0,8,0,3,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step218126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step218127⟩, True.intro⟩, step218128⟩, True.intro⟩, step218129⟩, True.intro⟩, True.intro⟩, step218130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79891 : Forces 13 101 10 [1,0,4,0,8,0,3,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step140464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140465⟩, True.intro⟩, step140466⟩, True.intro⟩, step140467⟩, True.intro⟩, True.intro⟩, step140468⟩, step140469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38040 : Forces 13 101 9 [1,0,4,0,8,0,3,6,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step79891
  decide +kernel

theorem step38041 : Forces 13 101 9 [1,0,4,0,0,8,3,6,0,0,5,2] [] Required := by
  refine priced 10005 [(417,p 0x32c98940c49c624c4d120831a3082),(833,p 0xca64a5034910830e1882),(625,p 0xba64a5034910830e1882)] ?_
  decide +kernel

theorem step38042 : Forces 13 101 9 [1,0,4,0,0,0,3,6,8,0,5,2] [] Required := by
  refine priced 10000 [(625,p 0x326292314818a3934cf1883162882),(125,p 0x326292314818a39344d1483162882),(708,p 0x14a5112c910830e1882),(292,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step38043 : Forces 13 101 9 [1,0,4,0,0,0,3,6,0,8,5,2] [] Required := by
  refine priced 10003 [(114,p 0x1931281893934511c83162882),(568,p 0x19312818939344f1883162882),(341,p 0x12949134910830e1882),(795,p 0x12948f2c910830e1882),(796,p 0x294a)] ?_
  decide +kernel

theorem step17067 : Forces 13 101 8 [1,0,4,0,0,0,3,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step38037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38038⟩, True.intro⟩, step38039⟩, step38040⟩, step38041⟩, True.intro⟩, True.intro⟩, step38042⟩, step38043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7863 : Forces 13 101 7 [1,0,4,0,0,0,3,6,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17067
  decide +kernel

theorem step38044 : Forces 13 101 9 [1,0,4,0,0,0,3,0,6,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step140470 : Forces 13 101 11 [1,8,4,0,0,0,3,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step140471 : Forces 13 101 11 [1,8,4,10,0,0,3,0,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step218131 : Forces 13 101 12 [1,8,4,0,10,0,3,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218132 : Forces 13 101 12 [1,8,4,11,10,0,3,0,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step439814 : Forces 13 101 16 [1,8,4,0,10,11,3,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step447393 : Forces 13 101 17 [1,8,4,15,10,11,3,0,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step447394 : Forces 13 101 17 [1,8,4,15,10,11,3,16,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step447395 : Forces 13 101 17 [1,8,4,15,10,11,3,0,6,16,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step439815 : Forces 13 101 16 [1,8,4,15,10,11,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step447393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447394⟩, True.intro⟩, step447395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439816 : Forces 13 101 16 [1,8,4,0,10,11,3,15,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step439817 : Forces 13 101 16 [1,8,4,0,10,11,3,0,6,15,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step421345 : Forces 13 101 15 [1,8,4,0,10,11,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step439814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439816⟩, True.intro⟩, step439817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382619 : Forces 13 101 14 [1,8,4,0,10,11,3,0,6,0,5,2] [] Required := by
  refine advance 5 7 ?_ step421345
  decide +kernel

theorem step311268 : Forces 13 101 13 [1,8,4,0,10,11,3,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step382619
  decide +kernel

theorem step218133 : Forces 13 101 12 [1,8,4,0,10,11,3,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step311268
  decide +kernel

theorem step439818 : Forces 13 101 16 [1,8,4,0,10,0,3,11,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step439819 : Forces 13 101 16 [1,8,4,15,10,0,3,11,6,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x19314922398a),(1428,p 0xa528398c)] ?_
  decide +kernel

theorem step447396 : Forces 13 101 17 [1,8,4,0,10,15,3,11,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447397 : Forces 13 101 17 [1,8,4,16,10,15,3,11,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step447398 : Forces 13 101 17 [1,8,4,0,10,15,3,11,6,16,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step439820 : Forces 13 101 16 [1,8,4,0,10,15,3,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step447396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439821 : Forces 13 101 16 [1,8,4,0,10,0,3,11,6,15,5,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step421346 : Forces 13 101 15 [1,8,4,0,10,0,3,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step439818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439819⟩, True.intro⟩, step439820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382620 : Forces 13 101 14 [1,8,4,0,10,0,3,11,6,0,5,2] [] Required := by
  refine advance 6 8 ?_ step421346
  decide +kernel

theorem step311269 : Forces 13 101 13 [1,8,4,0,10,0,3,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step382620
  decide +kernel

theorem step218134 : Forces 13 101 12 [1,8,4,0,10,0,3,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step311269
  decide +kernel

theorem step218135 : Forces 13 101 12 [1,8,4,0,10,0,3,0,6,11,5,2] [] Required := by
  refine priced 2 [(1,p 0x22420e1cc6122106)] ?_
  decide +kernel

theorem step140472 : Forces 13 101 11 [1,8,4,0,10,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step218131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218132⟩, True.intro⟩, step218133⟩, True.intro⟩, step218134⟩, True.intro⟩, step218135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140473 : Forces 13 101 11 [1,8,4,0,0,10,3,0,6,0,5,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step140474 : Forces 13 101 11 [1,8,4,0,0,0,3,10,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step140475 : Forces 13 101 11 [1,8,4,0,0,0,3,0,6,10,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c941c79658841842082102),(1666,p 0x44841c7962108),(3334,p 0x1a294a)] ?_
  decide +kernel

theorem step79892 : Forces 13 101 10 [1,8,4,0,0,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step140470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140471⟩, step140472⟩, step140473⟩, True.intro⟩, step140474⟩, True.intro⟩, step140475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38045 : Forces 13 101 9 [1,8,4,0,0,0,3,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step79892
  decide +kernel

theorem step38046 : Forces 13 101 9 [1,0,4,8,0,0,3,0,6,0,5,2] [] Required := by
  refine priced 4998 [(64,p 0x32629264c41caa6494820a31e3882),(64,p 0x32629264b41c9a239481ca3162882),(577,p 0x3262924c941c89e294814a3122082),(64,p 0x990838f14a50e1882)] ?_
  decide +kernel

theorem step79893 : Forces 13 101 10 [1,0,4,0,8,0,3,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step218136 : Forces 13 101 12 [1,9,4,0,8,0,3,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218137 : Forces 13 101 12 [1,9,4,11,8,0,3,0,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step218138 : Forces 13 101 12 [1,9,4,0,8,11,3,0,6,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step218139 : Forces 13 101 12 [1,9,4,0,8,0,3,11,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step218140 : Forces 13 101 12 [1,9,4,0,8,0,3,0,6,11,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(1666,p 0x89083873182108)] ?_
  decide +kernel

theorem step140476 : Forces 13 101 11 [1,9,4,0,8,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step218136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218137⟩, True.intro⟩, step218138⟩, True.intro⟩, step218139⟩, True.intro⟩, step218140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79894 : Forces 13 101 10 [1,9,4,0,8,0,3,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step140476
  decide +kernel

theorem step79895 : Forces 13 101 10 [1,0,4,9,8,0,3,0,6,0,5,2] [] Required := by
  refine priced 10003 [(227,p 0x19314932620e4c931439881cc3162882),(228,p 0x19314932620e4c831439881cc3162882),(227,p 0x193149264a0e4c831439881cc3162882),(341,p 0x64c524992838f1cc5162882),(227,p 0x64b524992838f1cc5162882)] ?_
  decide +kernel

theorem step140477 : Forces 13 101 11 [1,0,4,0,8,9,3,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step382621 : Forces 13 101 14 [1,10,4,0,8,9,3,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step382622 : Forces 13 101 14 [1,10,4,13,8,9,3,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step450723 : Forces 13 101 19 [1,10,4,0,8,9,3,13,6,0,5,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450724 : Forces 13 101 19 [1,10,4,18,8,9,3,13,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step450725 : Forces 13 101 19 [1,10,4,0,8,9,3,13,6,18,5,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step450040 : Forces 13 101 18 [1,10,4,0,8,9,3,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step450723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447399 : Forces 13 101 17 [1,10,4,0,8,9,3,13,6,0,5,2] [] Required := by
  refine advance 4 6 ?_ step450040
  decide +kernel

theorem step439822 : Forces 13 101 16 [1,10,4,0,8,9,3,13,6,0,5,2] [] Required := by
  refine advance 6 8 ?_ step447399
  decide +kernel

theorem step421347 : Forces 13 101 15 [1,10,4,0,8,9,3,13,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step439822
  decide +kernel

theorem step382623 : Forces 13 101 14 [1,10,4,0,8,9,3,13,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step421347
  decide +kernel

theorem step382624 : Forces 13 101 14 [1,10,4,0,8,9,3,0,6,13,5,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step311270 : Forces 13 101 13 [1,10,4,0,8,9,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step382621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382623⟩, True.intro⟩, step382624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218141 : Forces 13 101 12 [1,10,4,0,8,9,3,0,6,0,5,2] [] Required := by
  refine advance 5 7 ?_ step311270
  decide +kernel

theorem step140478 : Forces 13 101 11 [1,10,4,0,8,9,3,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step218141
  decide +kernel

theorem step140479 : Forces 13 101 11 [1,0,4,10,8,9,3,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step140480 : Forces 13 101 11 [1,0,4,0,8,9,3,10,6,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c520628e314618a29320831e3882),(371,p 0x19314918a40d1883122082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step140481 : Forces 13 101 11 [1,0,4,0,8,9,3,0,6,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step79896 : Forces 13 101 10 [1,0,4,0,8,9,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step140477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140478⟩, True.intro⟩, step140479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140480⟩, True.intro⟩, step140481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79897 : Forces 13 101 10 [1,0,4,0,8,0,3,9,6,0,5,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step79898 : Forces 13 101 10 [1,0,4,0,8,0,3,0,6,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38047 : Forces 13 101 9 [1,0,4,0,8,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step79893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79894⟩, True.intro⟩, step79895⟩, True.intro⟩, step79896⟩, True.intro⟩, step79897⟩, True.intro⟩, step79898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79899 : Forces 13 101 10 [1,0,4,0,0,8,3,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step311271 : Forces 13 101 13 [1,9,4,0,0,8,3,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step311272 : Forces 13 101 13 [1,9,4,12,0,8,3,0,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3262924c941c420c3c52902946),(1,p 0x3252924c941c420c3c52902946)] ?_
  decide +kernel

theorem step439823 : Forces 13 101 16 [1,9,4,0,12,8,3,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step447400 : Forces 13 101 17 [1,9,4,15,12,8,3,0,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step447401 : Forces 13 101 17 [1,9,4,15,12,8,3,16,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step447402 : Forces 13 101 17 [1,9,4,15,12,8,3,0,6,16,5,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step439824 : Forces 13 101 16 [1,9,4,15,12,8,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step447400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447401⟩, True.intro⟩, step447402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447403 : Forces 13 101 17 [1,9,4,0,12,8,3,15,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447404 : Forces 13 101 17 [1,9,4,16,12,8,3,15,6,0,5,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step447405 : Forces 13 101 17 [1,9,4,0,12,8,3,15,6,16,5,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step439825 : Forces 13 101 16 [1,9,4,0,12,8,3,15,6,0,5,2] [] Required := by
  refine splitGap ?_ step447403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439826 : Forces 13 101 16 [1,9,4,0,12,8,3,0,6,15,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step421348 : Forces 13 101 15 [1,9,4,0,12,8,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step439823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439825⟩, True.intro⟩, step439826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382625 : Forces 13 101 14 [1,9,4,0,12,8,3,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step421348
  decide +kernel

theorem step311273 : Forces 13 101 13 [1,9,4,0,12,8,3,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step382625
  decide +kernel

theorem step311274 : Forces 13 101 13 [1,9,4,0,0,8,3,12,6,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1931491e58841842082102),(1428,p 0xa5286922106),(1429,p 0x294a)] ?_
  decide +kernel

theorem step311275 : Forces 13 101 13 [1,9,4,0,0,8,3,0,6,12,5,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e58841842082102)] ?_
  decide +kernel

theorem step218142 : Forces 13 101 12 [1,9,4,0,0,8,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step311271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311272⟩, step311273⟩, True.intro⟩, True.intro⟩, step311274⟩, True.intro⟩, step311275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140482 : Forces 13 101 11 [1,9,4,0,0,8,3,0,6,0,5,2] [] Required := by
  refine advance 5 7 ?_ step218142
  decide +kernel

theorem step79900 : Forces 13 101 10 [1,9,4,0,0,8,3,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step140482
  decide +kernel

theorem step79901 : Forces 13 101 10 [1,0,4,9,0,8,3,0,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step140483 : Forces 13 101 11 [1,0,4,0,9,8,3,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step140484 : Forces 13 101 11 [1,10,4,0,9,8,3,0,6,0,5,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step140485 : Forces 13 101 11 [1,0,4,10,9,8,3,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step140486 : Forces 13 101 11 [1,0,4,0,9,8,3,10,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x19314914a40f1c83122082),(1,p 0xc98a48b10830e1882)] ?_
  decide +kernel

theorem step140487 : Forces 13 101 11 [1,0,4,0,9,8,3,0,6,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step79902 : Forces 13 101 10 [1,0,4,0,9,8,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step140483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140484⟩, True.intro⟩, step140485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140486⟩, True.intro⟩, step140487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79903 : Forces 13 101 10 [1,0,4,0,0,8,3,9,6,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x19314918a40c51c628c55320831e3882),(252,p 0x19314918a40c51c628c4d120831a3082),(1263,p 0x629434910830e1882),(303,p 0x10840a1082)] ?_
  decide +kernel

theorem step79904 : Forces 13 101 10 [1,0,4,0,0,8,3,0,6,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step38048 : Forces 13 101 9 [1,0,4,0,0,8,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step79899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79900⟩, True.intro⟩, step79901⟩, step79902⟩, True.intro⟩, True.intro⟩, step79903⟩, True.intro⟩, step79904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38049 : Forces 13 101 9 [1,0,4,0,0,0,3,8,6,0,5,2] [] Required := by
  refine priced 10000 [(625,p 0x326292314818a3934cf1883162882),(125,p 0x326292314818a39344d1483162882),(708,p 0x14a5112c910830e1882),(292,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step38050 : Forces 13 101 9 [1,0,4,0,0,0,3,0,6,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step17068 : Forces 13 101 8 [1,0,4,0,0,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38045⟩, True.intro⟩, step38046⟩, step38047⟩, step38048⟩, True.intro⟩, step38049⟩, True.intro⟩, step38050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7864 : Forces 13 101 7 [1,0,4,0,0,0,3,0,6,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17068
  decide +kernel

theorem step38051 : Forces 13 101 9 [1,0,4,0,0,0,3,0,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step38052 : Forces 13 101 9 [1,8,4,0,0,0,3,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step38053 : Forces 13 101 9 [1,0,4,8,0,0,3,0,0,6,5,2] [] Required := by
  refine priced 10000 [(370,p 0x1964c41c9a239481ca3162882),(741,p 0x194c941c89e314814a3122082),(185,p 0xaa2420e3cb14a40e1882),(185,p 0x9a2420e3cb14a40e1882),(186,p 0x26890838f14a50e1882),(185,p 0x890838f14a50a1082)] ?_
  decide +kernel

theorem step79905 : Forces 13 101 10 [1,0,4,0,8,0,3,0,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step79906 : Forces 13 101 10 [1,9,4,0,8,0,3,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step79907 : Forces 13 101 10 [1,0,4,9,8,0,3,0,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step79908 : Forces 13 101 10 [1,0,4,0,8,9,3,0,0,6,5,2] [] Required := by
  refine priced 10003 [(77,p 0xcaa4a0e210610828f1c83162882),(154,p 0xcaa4a0e210610828f1883122082),(77,p 0xca64a0e210610828f1883122082),(923,p 0x653250710830b14830e1882),(77,p 0x653210710830b14830e1882),(1000,p 0x551210710830b10830e1882)] ?_
  decide +kernel

theorem step140488 : Forces 13 101 11 [1,0,4,0,8,0,3,9,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step140489 : Forces 13 101 11 [1,10,4,0,8,0,3,9,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step140490 : Forces 13 101 11 [1,0,4,10,8,0,3,9,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e44831439881cc3162882),(2,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step140491 : Forces 13 101 11 [1,0,4,0,8,10,3,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step140492 : Forces 13 101 11 [1,0,4,0,8,0,3,9,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step79909 : Forces 13 101 10 [1,0,4,0,8,0,3,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step140488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140489⟩, True.intro⟩, step140490⟩, True.intro⟩, step140491⟩, True.intro⟩, True.intro⟩, step140492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79910 : Forces 13 101 10 [1,0,4,0,8,0,3,0,9,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38054 : Forces 13 101 9 [1,0,4,0,8,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step79905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79906⟩, True.intro⟩, step79907⟩, True.intro⟩, step79908⟩, True.intro⟩, step79909⟩, step79910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38055 : Forces 13 101 9 [1,0,4,0,0,8,3,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step38056 : Forces 13 101 9 [1,0,4,0,0,0,3,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step38057 : Forces 13 101 9 [1,0,4,0,0,0,3,0,8,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step17069 : Forces 13 101 8 [1,0,4,0,0,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step38051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38052⟩, True.intro⟩, step38053⟩, step38054⟩, step38055⟩, True.intro⟩, step38056⟩, step38057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7865 : Forces 13 101 7 [1,0,4,0,0,0,3,0,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step17069
  decide +kernel

theorem step3062 : Forces 13 101 6 [1,0,0,4,0,0,3,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c9283934472905962882),(1,p 0x32cb299283913c62904922082),(1,p 0x32ca6990838f34529038e1882)] ?_
  decide +kernel

theorem step17070 : Forces 13 101 8 [1,5,0,4,0,0,3,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step17071 : Forces 13 101 8 [1,5,7,4,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32cb299283913c52902946),(1,p 0x32caa99283913c52902946)] ?_
  decide +kernel

end Pure13L101
