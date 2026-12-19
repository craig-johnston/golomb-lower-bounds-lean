import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31124 : Forces 13 101 9 [1,0,6,0,0,7,4,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step121086 : Forces 13 101 11 [1,8,6,0,0,7,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step121087 : Forces 13 101 11 [1,8,6,10,0,7,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0x6594c941c420c3c62902946),(667,p 0x329a6420e21061a2948),(667,p 0x264210)] ?_
  decide +kernel

theorem step121088 : Forces 13 101 11 [1,8,6,0,10,7,4,0,0,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x174d12107122106)] ?_
  decide +kernel

theorem step121089 : Forces 13 101 11 [1,8,6,0,0,7,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step281422 : Forces 13 101 13 [1,8,6,0,0,7,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step364595 : Forces 13 101 14 [1,8,6,12,0,7,4,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364596 : Forces 13 101 14 [1,8,6,12,13,7,4,0,10,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step364597 : Forces 13 101 14 [1,8,6,12,0,7,4,13,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step364598 : Forces 13 101 14 [1,8,6,12,0,7,4,0,10,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step281423 : Forces 13 101 13 [1,8,6,12,0,7,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step364595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364596⟩, True.intro⟩, True.intro⟩, step364597⟩, True.intro⟩, step364598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364599 : Forces 13 101 14 [1,8,6,0,12,7,4,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364600 : Forces 13 101 14 [1,8,6,13,12,7,4,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step364601 : Forces 13 101 14 [1,8,6,0,12,7,4,13,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step364602 : Forces 13 101 14 [1,8,6,0,12,7,4,0,10,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step281424 : Forces 13 101 13 [1,8,6,0,12,7,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step364599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364601⟩, True.intro⟩, step364602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281425 : Forces 13 101 13 [1,8,6,0,0,7,4,12,10,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x2d4a162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step281426 : Forces 13 101 13 [1,8,6,0,0,7,4,0,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step193069 : Forces 13 101 12 [1,8,6,0,0,7,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step281422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281423⟩, step281424⟩, True.intro⟩, True.intro⟩, step281425⟩, True.intro⟩, step281426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121090 : Forces 13 101 11 [1,8,6,0,0,7,4,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step193069
  decide +kernel

theorem step121091 : Forces 13 101 11 [1,8,6,0,0,7,4,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65938 : Forces 13 101 10 [1,8,6,0,0,7,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step121086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121087⟩, step121088⟩, True.intro⟩, True.intro⟩, step121089⟩, step121090⟩, step121091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31125 : Forces 13 101 9 [1,8,6,0,0,7,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65938
  decide +kernel

theorem step65939 : Forces 13 101 10 [1,0,6,8,0,7,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step65940 : Forces 13 101 10 [1,9,6,8,0,7,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6594c941c420c3c62902946),(715,p 0x32ba64a0e21061e3148),(714,p 0x194d321071a2948),(714,p 0x264210)] ?_
  decide +kernel

theorem step65941 : Forces 13 101 10 [1,0,6,8,9,7,4,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step121092 : Forces 13 101 11 [1,0,6,8,0,7,4,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step121093 : Forces 13 101 11 [1,10,6,8,0,7,4,9,0,0,2,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step121094 : Forces 13 101 11 [1,0,6,8,10,7,4,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step121095 : Forces 13 101 11 [1,0,6,8,0,7,4,9,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step121096 : Forces 13 101 11 [1,0,6,8,0,7,4,9,0,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a04a4e252622394818a3122082),(1,p 0x14a50a1082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step65942 : Forces 13 101 10 [1,0,6,8,0,7,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step121092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121093⟩, True.intro⟩, True.intro⟩, step121094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121095⟩, step121096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65943 : Forces 13 101 10 [1,0,6,8,0,7,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step65944 : Forces 13 101 10 [1,0,6,8,0,7,4,0,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step31126 : Forces 13 101 9 [1,0,6,8,0,7,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65940⟩, True.intro⟩, True.intro⟩, step65941⟩, True.intro⟩, True.intro⟩, step65942⟩, step65943⟩, step65944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65945 : Forces 13 101 10 [1,0,6,0,8,7,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step65946 : Forces 13 101 10 [1,9,6,0,8,7,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step65947 : Forces 13 101 10 [1,0,6,9,8,7,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step65948 : Forces 13 101 10 [1,0,6,0,8,7,4,9,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step121097 : Forces 13 101 11 [1,0,6,0,8,7,4,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step121098 : Forces 13 101 11 [1,10,6,0,8,7,4,0,9,0,2,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step121099 : Forces 13 101 11 [1,0,6,10,8,7,4,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step121100 : Forces 13 101 11 [1,0,6,0,8,7,4,10,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step121101 : Forces 13 101 11 [1,0,6,0,8,7,4,0,9,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step65949 : Forces 13 101 10 [1,0,6,0,8,7,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step121097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121098⟩, True.intro⟩, step121099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121100⟩, True.intro⟩, step121101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65950 : Forces 13 101 10 [1,0,6,0,8,7,4,0,0,9,2,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step31127 : Forces 13 101 9 [1,0,6,0,8,7,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65946⟩, True.intro⟩, step65947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65948⟩, step65949⟩, step65950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31128 : Forces 13 101 9 [1,0,6,0,0,7,4,8,0,0,2,3] [] Required := by
  refine priced 10000 [(294,p 0x32c98940c49c624c4d120831e3882),(98,p 0x32c98940c49c624c4d120831a3082),(588,p 0x194c94a04a4e34910830e1882),(785,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step65951 : Forces 13 101 10 [1,0,6,0,0,7,4,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step281427 : Forces 13 101 13 [1,9,6,0,0,7,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step281428 : Forces 13 101 13 [1,9,6,12,0,7,4,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step364603 : Forces 13 101 14 [1,9,6,0,12,7,4,0,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364604 : Forces 13 101 14 [1,9,6,13,12,7,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step411934 : Forces 13 101 15 [1,9,6,0,12,7,4,13,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411935 : Forces 13 101 15 [1,9,6,14,12,7,4,13,8,0,2,3] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step411936 : Forces 13 101 15 [1,9,6,0,12,7,4,13,8,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step364605 : Forces 13 101 14 [1,9,6,0,12,7,4,13,8,0,2,3] [] Required := by
  refine splitGap ?_ step411934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364606 : Forces 13 101 14 [1,9,6,0,12,7,4,0,8,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step281429 : Forces 13 101 13 [1,9,6,0,12,7,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step364603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364605⟩, True.intro⟩, step364606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281430 : Forces 13 101 13 [1,9,6,0,0,7,4,12,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step281431 : Forces 13 101 13 [1,9,6,0,0,7,4,0,8,12,2,3] [] Required := by
  refine priced 5 [(1,p 0x99083884187922106),(1,p 0x21081a2108)] ?_
  decide +kernel

theorem step193070 : Forces 13 101 12 [1,9,6,0,0,7,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281428⟩, step281429⟩, True.intro⟩, True.intro⟩, step281430⟩, True.intro⟩, step281431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121102 : Forces 13 101 11 [1,9,6,0,0,7,4,0,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step193070
  decide +kernel

theorem step65952 : Forces 13 101 10 [1,9,6,0,0,7,4,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121102
  decide +kernel

theorem step65953 : Forces 13 101 10 [1,0,6,9,0,7,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step121103 : Forces 13 101 11 [1,0,6,0,9,7,4,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step121104 : Forces 13 101 11 [1,10,6,0,9,7,4,0,8,0,2,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step121105 : Forces 13 101 11 [1,0,6,10,9,7,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step121106 : Forces 13 101 11 [1,0,6,0,9,7,4,10,8,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step121107 : Forces 13 101 11 [1,0,6,0,9,7,4,0,8,10,2,3] [] Required := by
  refine collision 4 7 8 11 20 ?_
  decide +kernel

theorem step65954 : Forces 13 101 10 [1,0,6,0,9,7,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step121103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121104⟩, True.intro⟩, step121105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121106⟩, True.intro⟩, step121107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65955 : Forces 13 101 10 [1,0,6,0,0,7,4,9,8,0,2,3] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c4d120831a3082),(1022,p 0x629434910830e1882),(114,p 0x529434910830e1882),(454,p 0x10840a1082)] ?_
  decide +kernel

theorem step65956 : Forces 13 101 10 [1,0,6,0,0,7,4,0,8,9,2,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step31129 : Forces 13 101 9 [1,0,6,0,0,7,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step65951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65952⟩, True.intro⟩, step65953⟩, step65954⟩, True.intro⟩, True.intro⟩, step65955⟩, True.intro⟩, step65956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31130 : Forces 13 101 9 [1,0,6,0,0,7,4,0,0,8,2,3] [] Required := by
  refine priced 50 [(1,p 0x1964b41c4a0c44f1c83122082),(2,p 0x194c941c420c3cd1483122082),(2,p 0x194c841c420c3cb10830e1882),(4,p 0x1744841c420c3cb10830e1882),(4,p 0x9a2420e2c910830a1082)] ?_
  decide +kernel

theorem step14165 : Forces 13 101 8 [1,0,6,0,0,7,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step31124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31125⟩, True.intro⟩, step31126⟩, step31127⟩, True.intro⟩, True.intro⟩, step31128⟩, step31129⟩, step31130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31131 : Forces 13 101 9 [1,0,6,0,0,0,4,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step121108 : Forces 13 101 11 [1,8,6,0,0,0,4,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step121109 : Forces 13 101 11 [1,8,6,10,0,0,4,7,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x194c94a07962948)] ?_
  decide +kernel

theorem step281432 : Forces 13 101 13 [1,8,6,0,10,0,4,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step364607 : Forces 13 101 14 [1,8,6,12,10,0,4,7,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364608 : Forces 13 101 14 [1,8,6,12,10,13,4,7,0,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step445712 : Forces 13 101 17 [1,8,6,12,10,0,4,7,13,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step445713 : Forces 13 101 17 [1,8,6,12,10,16,4,7,13,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step445714 : Forces 13 101 17 [1,8,6,12,10,0,4,7,13,16,2,3] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step435723 : Forces 13 101 16 [1,8,6,12,10,0,4,7,13,0,2,3] [] Required := by
  refine splitGap ?_ step445712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411937 : Forces 13 101 15 [1,8,6,12,10,0,4,7,13,0,2,3] [] Required := by
  refine advance 0 3 ?_ step435723
  decide +kernel

theorem step364609 : Forces 13 101 14 [1,8,6,12,10,0,4,7,13,0,2,3] [] Required := by
  refine advance 1 3 ?_ step411937
  decide +kernel

theorem step364610 : Forces 13 101 14 [1,8,6,12,10,0,4,7,0,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step281433 : Forces 13 101 13 [1,8,6,12,10,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step364607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364608⟩, True.intro⟩, True.intro⟩, step364609⟩, step364610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281434 : Forces 13 101 13 [1,8,6,0,10,12,4,7,0,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step364611 : Forces 13 101 14 [1,8,6,0,10,0,4,7,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step364612 : Forces 13 101 14 [1,8,6,13,10,0,4,7,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step364613 : Forces 13 101 14 [1,8,6,0,10,13,4,7,12,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step364614 : Forces 13 101 14 [1,8,6,0,10,0,4,7,12,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step281435 : Forces 13 101 13 [1,8,6,0,10,0,4,7,12,0,2,3] [] Required := by
  refine splitGap ?_ step364611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364612⟩, True.intro⟩, step364613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281436 : Forces 13 101 13 [1,8,6,0,10,0,4,7,0,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step193071 : Forces 13 101 12 [1,8,6,0,10,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step281432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281433⟩, True.intro⟩, step281434⟩, True.intro⟩, True.intro⟩, step281435⟩, step281436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121110 : Forces 13 101 11 [1,8,6,0,10,0,4,7,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step193071
  decide +kernel

theorem step121111 : Forces 13 101 11 [1,8,6,0,0,10,4,7,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step121112 : Forces 13 101 11 [1,8,6,0,0,0,4,7,10,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x2d4a1e5922106),(1,p 0x294a)] ?_
  decide +kernel

theorem step121113 : Forces 13 101 11 [1,8,6,0,0,0,4,7,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65957 : Forces 13 101 10 [1,8,6,0,0,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step121108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121109⟩, step121110⟩, step121111⟩, True.intro⟩, True.intro⟩, step121112⟩, step121113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31132 : Forces 13 101 9 [1,8,6,0,0,0,4,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65957
  decide +kernel

theorem step65958 : Forces 13 101 10 [1,0,6,8,0,0,4,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step65959 : Forces 13 101 10 [1,9,6,8,0,0,4,7,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x32992940949c89a2948),(1666,p 0x194c94a07962948),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step65960 : Forces 13 101 10 [1,0,6,8,9,0,4,7,0,0,2,3] [] Required := by
  refine priced 10002 [(588,p 0x1964c4a0624e4c831441881cc3162882),(637,p 0x653252812939118c5122082),(50,p 0x194c94a04a4e1cc6122082),(294,p 0x324a5218c60e1882)] ?_
  decide +kernel

theorem step121114 : Forces 13 101 11 [1,0,6,8,0,9,4,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step121115 : Forces 13 101 11 [1,10,6,8,0,9,4,7,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step121116 : Forces 13 101 11 [1,0,6,8,10,9,4,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step121117 : Forces 13 101 11 [1,0,6,8,0,9,4,7,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step121118 : Forces 13 101 11 [1,0,6,8,0,9,4,7,0,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a04a4e252622394818a3122082),(1,p 0x14a50a1082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step65961 : Forces 13 101 10 [1,0,6,8,0,9,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step121114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121115⟩, True.intro⟩, True.intro⟩, step121116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121117⟩, step121118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65962 : Forces 13 101 10 [1,0,6,8,0,0,4,7,9,0,2,3] [] Required := by
  refine priced 10000 [(545,p 0x19314918a40c51c9a241481ca3162882),(182,p 0x64b52489a294814a3122082),(455,p 0x64a52489a294814a3122082),(182,p 0x32529244b14a4122082),(363,p 0x18c60a1082)] ?_
  decide +kernel

theorem step65963 : Forces 13 101 10 [1,0,6,8,0,0,4,7,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step31133 : Forces 13 101 9 [1,0,6,8,0,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step65958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65959⟩, True.intro⟩, True.intro⟩, step65960⟩, step65961⟩, True.intro⟩, True.intro⟩, step65962⟩, step65963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65964 : Forces 13 101 10 [1,0,6,0,8,0,4,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step281437 : Forces 13 101 13 [1,9,6,0,8,0,4,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step364615 : Forces 13 101 14 [1,9,6,12,8,0,4,7,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364616 : Forces 13 101 14 [1,9,6,12,8,13,4,7,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a50)] ?_
  decide +kernel

theorem step364617 : Forces 13 101 14 [1,9,6,12,8,0,4,7,13,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step364618 : Forces 13 101 14 [1,9,6,12,8,0,4,7,0,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step281438 : Forces 13 101 13 [1,9,6,12,8,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step364615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364616⟩, True.intro⟩, True.intro⟩, step364617⟩, step364618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281439 : Forces 13 101 13 [1,9,6,0,8,12,4,7,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step364619 : Forces 13 101 14 [1,9,6,0,8,0,4,7,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step364620 : Forces 13 101 14 [1,9,6,13,8,0,4,7,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step364621 : Forces 13 101 14 [1,9,6,0,8,13,4,7,12,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x314a162106)] ?_
  decide +kernel

theorem step364622 : Forces 13 101 14 [1,9,6,0,8,0,4,7,12,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step281440 : Forces 13 101 13 [1,9,6,0,8,0,4,7,12,0,2,3] [] Required := by
  refine splitGap ?_ step364619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364620⟩, True.intro⟩, step364621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281441 : Forces 13 101 13 [1,9,6,0,8,0,4,7,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step193072 : Forces 13 101 12 [1,9,6,0,8,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step281437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281438⟩, True.intro⟩, step281439⟩, True.intro⟩, True.intro⟩, step281440⟩, step281441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121119 : Forces 13 101 11 [1,9,6,0,8,0,4,7,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step193072
  decide +kernel

theorem step65965 : Forces 13 101 10 [1,9,6,0,8,0,4,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121119
  decide +kernel

theorem step121120 : Forces 13 101 11 [1,0,6,9,8,0,4,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step121121 : Forces 13 101 11 [1,10,6,9,8,0,4,7,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step121122 : Forces 13 101 11 [1,0,6,9,8,10,4,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step121123 : Forces 13 101 11 [1,0,6,9,8,0,4,7,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step121124 : Forces 13 101 11 [1,0,6,9,8,0,4,7,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step65966 : Forces 13 101 10 [1,0,6,9,8,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step121120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121122⟩, True.intro⟩, True.intro⟩, step121123⟩, step121124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65967 : Forces 13 101 10 [1,0,6,0,8,9,4,7,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step65968 : Forces 13 101 10 [1,0,6,0,8,0,4,7,9,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step65969 : Forces 13 101 10 [1,0,6,0,8,0,4,7,0,9,2,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step31134 : Forces 13 101 9 [1,0,6,0,8,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step65964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65965⟩, True.intro⟩, step65966⟩, True.intro⟩, step65967⟩, True.intro⟩, True.intro⟩, step65968⟩, step65969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31135 : Forces 13 101 9 [1,0,6,0,0,8,4,7,0,0,2,3] [] Required := by
  refine priced 10000 [(294,p 0x32c98940c49c624c4d120831e3882),(98,p 0x32c98940c49c624c4d120831a3082),(588,p 0x194c94a04a4e34910830e1882),(785,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step31136 : Forces 13 101 9 [1,0,6,0,0,0,4,7,8,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x326292314818a3934cf1883162882),(555,p 0x16a50f2c910830e1882),(371,p 0xf2c910830e1882),(185,p 0x14a50a1082)] ?_
  decide +kernel

theorem step31137 : Forces 13 101 9 [1,0,6,0,0,0,4,7,0,8,2,3] [] Required := by
  refine priced 9998 [(714,p 0x19312818939344f1883162882),(715,p 0x4a523cb10840a1082),(1428,p 0x34b10840a1082)] ?_
  decide +kernel

theorem step14166 : Forces 13 101 8 [1,0,6,0,0,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step31131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31132⟩, True.intro⟩, step31133⟩, step31134⟩, step31135⟩, True.intro⟩, True.intro⟩, step31136⟩, step31137⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
