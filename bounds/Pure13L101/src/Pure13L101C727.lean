import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31239 : Forces 13 101 9 [1,0,7,0,0,6,4,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step193481 : Forces 13 101 12 [1,8,7,0,0,6,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step281983 : Forces 13 101 13 [1,8,7,11,0,6,4,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step281984 : Forces 13 101 13 [1,8,7,11,12,6,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step281985 : Forces 13 101 13 [1,8,7,11,0,6,4,12,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step364872 : Forces 13 101 14 [1,8,7,11,0,6,4,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364873 : Forces 13 101 14 [1,8,7,11,13,6,4,0,12,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x3262924c941c420c),(1,p 0x3252924c941c420c)] ?_
  decide +kernel

theorem step412073 : Forces 13 101 15 [1,8,7,11,0,6,4,13,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412074 : Forces 13 101 15 [1,8,7,11,14,6,4,13,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step412075 : Forces 13 101 15 [1,8,7,11,0,6,4,13,12,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step364874 : Forces 13 101 14 [1,8,7,11,0,6,4,13,12,0,2,3] [] Required := by
  refine splitGap ?_ step412073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364875 : Forces 13 101 14 [1,8,7,11,0,6,4,0,12,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step281986 : Forces 13 101 13 [1,8,7,11,0,6,4,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step364872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364873⟩, True.intro⟩, True.intro⟩, step364874⟩, True.intro⟩, step364875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281987 : Forces 13 101 13 [1,8,7,11,0,6,4,0,0,12,2,3] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e21061e3148),(1428,p 0x1344841c314a)] ?_
  decide +kernel

theorem step193482 : Forces 13 101 12 [1,8,7,11,0,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step281983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281984⟩, True.intro⟩, True.intro⟩, step281985⟩, step281986⟩, step281987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193483 : Forces 13 101 12 [1,8,7,0,11,6,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x329a6420e2106162106),(1666,p 0x194d12107162106)] ?_
  decide +kernel

theorem step193484 : Forces 13 101 12 [1,8,7,0,0,6,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step281988 : Forces 13 101 13 [1,8,7,0,0,6,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step364876 : Forces 13 101 14 [1,8,7,12,0,6,4,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364877 : Forces 13 101 14 [1,8,7,12,13,6,4,0,11,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step364878 : Forces 13 101 14 [1,8,7,12,0,6,4,13,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step364879 : Forces 13 101 14 [1,8,7,12,0,6,4,0,11,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step281989 : Forces 13 101 13 [1,8,7,12,0,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step364876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364877⟩, True.intro⟩, True.intro⟩, step364878⟩, True.intro⟩, step364879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364880 : Forces 13 101 14 [1,8,7,0,12,6,4,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step412076 : Forces 13 101 15 [1,8,7,13,12,6,4,0,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step412077 : Forces 13 101 15 [1,8,7,13,12,6,4,14,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step412078 : Forces 13 101 15 [1,8,7,13,12,6,4,0,11,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step364881 : Forces 13 101 14 [1,8,7,13,12,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step412076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412077⟩, True.intro⟩, step412078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412079 : Forces 13 101 15 [1,8,7,0,12,6,4,13,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450910 : Forces 13 101 20 [1,8,7,14,12,6,4,13,11,0,2,3] [19] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450911 : Forces 13 101 20 [1,8,7,14,12,6,4,13,11,19,2,3] [] Required := by
  refine collision 7 9 9 12 24 ?_
  decide +kernel

theorem step450592 : Forces 13 101 19 [1,8,7,14,12,6,4,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step450910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449565 : Forces 13 101 18 [1,8,7,14,12,6,4,13,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step450592
  decide +kernel

theorem step445752 : Forces 13 101 17 [1,8,7,14,12,6,4,13,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step449565
  decide +kernel

theorem step435779 : Forces 13 101 16 [1,8,7,14,12,6,4,13,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step445752
  decide +kernel

theorem step412080 : Forces 13 101 15 [1,8,7,14,12,6,4,13,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step435779
  decide +kernel

theorem step412081 : Forces 13 101 15 [1,8,7,0,12,6,4,13,11,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step364882 : Forces 13 101 14 [1,8,7,0,12,6,4,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step412079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364883 : Forces 13 101 14 [1,8,7,0,12,6,4,0,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step281990 : Forces 13 101 13 [1,8,7,0,12,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step364880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364882⟩, True.intro⟩, step364883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281991 : Forces 13 101 13 [1,8,7,0,0,6,4,12,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step281992 : Forces 13 101 13 [1,8,7,0,0,6,4,0,11,12,2,3] [] Required := by
  refine priced 5 [(1,p 0x99083884187922106),(1,p 0x21081a2108)] ?_
  decide +kernel

theorem step193485 : Forces 13 101 12 [1,8,7,0,0,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step281988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281989⟩, step281990⟩, True.intro⟩, True.intro⟩, step281991⟩, True.intro⟩, step281992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193486 : Forces 13 101 12 [1,8,7,0,0,6,4,0,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121379 : Forces 13 101 11 [1,8,7,0,0,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step193481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193482⟩, step193483⟩, True.intro⟩, True.intro⟩, step193484⟩, step193485⟩, step193486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66178 : Forces 13 101 10 [1,8,7,0,0,6,4,0,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step121379
  decide +kernel

theorem step31240 : Forces 13 101 9 [1,8,7,0,0,6,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66178
  decide +kernel

theorem step66179 : Forces 13 101 10 [1,0,7,8,0,6,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step66180 : Forces 13 101 10 [1,9,7,8,0,6,4,0,0,0,2,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step66181 : Forces 13 101 10 [1,0,7,8,9,6,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step193487 : Forces 13 101 12 [1,0,7,8,0,6,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step193488 : Forces 13 101 12 [1,11,7,8,0,6,4,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step193489 : Forces 13 101 12 [1,0,7,8,11,6,4,9,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step193490 : Forces 13 101 12 [1,0,7,8,0,6,4,9,11,0,2,3] [] Required := by
  refine priced 9998 [(222,p 0xc98a48c520628e314626494820a31e3882),(1111,p 0xc98a48f18a4122082),(334,p 0xa1082)] ?_
  decide +kernel

theorem step193491 : Forces 13 101 12 [1,0,7,8,0,6,4,9,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121380 : Forces 13 101 11 [1,0,7,8,0,6,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step193487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step193488⟩, True.intro⟩, True.intro⟩, step193489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193490⟩, step193491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66182 : Forces 13 101 10 [1,0,7,8,0,6,4,9,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step121380
  decide +kernel

theorem step66183 : Forces 13 101 10 [1,0,7,8,0,6,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step66184 : Forces 13 101 10 [1,0,7,8,0,6,4,0,0,9,2,3] [] Required := by
  refine priced 9999 [(217,p 0xcb2520e250622394818a3122082),(218,p 0xcb24a0e25061e394818a3122082),(869,p 0xca6420e21061e314814a3122082),(1087,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step31241 : Forces 13 101 9 [1,0,7,8,0,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step66179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66180⟩, True.intro⟩, True.intro⟩, step66181⟩, True.intro⟩, True.intro⟩, step66182⟩, step66183⟩, step66184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66185 : Forces 13 101 10 [1,0,7,0,8,6,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step66186 : Forces 13 101 10 [1,9,7,0,8,6,4,0,0,0,2,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step66187 : Forces 13 101 10 [1,0,7,9,8,6,4,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step66188 : Forces 13 101 10 [1,0,7,0,8,6,4,9,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step193492 : Forces 13 101 12 [1,0,7,0,8,6,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step193493 : Forces 13 101 12 [1,11,7,0,8,6,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step193494 : Forces 13 101 12 [1,0,7,11,8,6,4,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step193495 : Forces 13 101 12 [1,0,7,0,8,6,4,11,9,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0xc98a48c520628e314616a29320831e3882),(689,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step193496 : Forces 13 101 12 [1,0,7,0,8,6,4,0,9,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x13250710830f14830e1882),(1,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step121381 : Forces 13 101 11 [1,0,7,0,8,6,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step193492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step193493⟩, True.intro⟩, step193494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193495⟩, True.intro⟩, step193496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66189 : Forces 13 101 10 [1,0,7,0,8,6,4,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step121381
  decide +kernel

theorem step66190 : Forces 13 101 10 [1,0,7,0,8,6,4,0,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step31242 : Forces 13 101 9 [1,0,7,0,8,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step66185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66186⟩, True.intro⟩, step66187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66188⟩, step66189⟩, step66190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31243 : Forces 13 101 9 [1,0,7,0,0,6,4,8,0,0,2,3] [] Required := by
  refine priced 10000 [(294,p 0x32c98940c49c624c4d120831e3882),(98,p 0x32c98940c49c624c4d120831a3082),(588,p 0x194c94a04a4e34910830e1882),(785,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step66191 : Forces 13 101 10 [1,0,7,0,0,6,4,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step66192 : Forces 13 101 10 [1,9,7,0,0,6,4,0,8,0,2,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step66193 : Forces 13 101 10 [1,0,7,9,0,6,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step193497 : Forces 13 101 12 [1,0,7,0,9,6,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step193498 : Forces 13 101 12 [1,11,7,0,9,6,4,0,8,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step193499 : Forces 13 101 12 [1,0,7,11,9,6,4,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step193500 : Forces 13 101 12 [1,0,7,0,9,6,4,11,8,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step193501 : Forces 13 101 12 [1,0,7,0,9,6,4,0,8,11,2,3] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step121382 : Forces 13 101 11 [1,0,7,0,9,6,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step193497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step193498⟩, True.intro⟩, step193499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193500⟩, True.intro⟩, step193501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66194 : Forces 13 101 10 [1,0,7,0,9,6,4,0,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step121382
  decide +kernel

theorem step66195 : Forces 13 101 10 [1,0,7,0,0,6,4,9,8,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x19314918a40c51c528c4d11c83162882),(454,p 0x325a923cb1083122082),(909,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step66196 : Forces 13 101 10 [1,0,7,0,0,6,4,0,8,9,2,3] [] Required := by
  refine priced 9998 [(294,p 0x64a41c4a0c44f1883122082),(882,p 0x4c841c420c3cb10830e1882),(883,p 0x22420e34910830a1082),(588,p 0x421034910830a1082),(882,p 0x42102c910830a1082)] ?_
  decide +kernel

theorem step31244 : Forces 13 101 9 [1,0,7,0,0,6,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step66191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66192⟩, True.intro⟩, step66193⟩, step66194⟩, True.intro⟩, True.intro⟩, step66195⟩, True.intro⟩, step66196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31245 : Forces 13 101 9 [1,0,7,0,0,6,4,0,0,8,2,3] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step14187 : Forces 13 101 8 [1,0,7,0,0,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step31239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31240⟩, True.intro⟩, step31241⟩, step31242⟩, True.intro⟩, True.intro⟩, step31243⟩, step31244⟩, step31245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31246 : Forces 13 101 9 [1,0,0,7,0,6,4,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step193502 : Forces 13 101 12 [1,8,0,7,0,6,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step281993 : Forces 13 101 13 [1,8,11,7,0,6,4,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step281994 : Forces 13 101 13 [1,8,11,7,12,6,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step364884 : Forces 13 101 14 [1,8,11,7,0,6,4,12,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step364885 : Forces 13 101 14 [1,8,11,7,13,6,4,12,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step412082 : Forces 13 101 15 [1,8,11,7,0,6,4,12,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412083 : Forces 13 101 15 [1,8,11,7,14,6,4,12,13,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step412084 : Forces 13 101 15 [1,8,11,7,0,6,4,12,13,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step364886 : Forces 13 101 14 [1,8,11,7,0,6,4,12,13,0,2,3] [] Required := by
  refine splitGap ?_ step412082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364887 : Forces 13 101 14 [1,8,11,7,0,6,4,12,0,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step281995 : Forces 13 101 13 [1,8,11,7,0,6,4,12,0,0,2,3] [] Required := by
  refine splitGap ?_ step364884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364886⟩, step364887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364888 : Forces 13 101 14 [1,8,11,7,0,6,4,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364889 : Forces 13 101 14 [1,8,11,7,13,6,4,0,12,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step412085 : Forces 13 101 15 [1,8,11,7,0,6,4,13,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412086 : Forces 13 101 15 [1,8,11,7,14,6,4,13,12,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step412087 : Forces 13 101 15 [1,8,11,7,0,6,4,13,12,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step364890 : Forces 13 101 14 [1,8,11,7,0,6,4,13,12,0,2,3] [] Required := by
  refine splitGap ?_ step412085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364891 : Forces 13 101 14 [1,8,11,7,0,6,4,0,12,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step281996 : Forces 13 101 13 [1,8,11,7,0,6,4,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step364888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364889⟩, True.intro⟩, True.intro⟩, step364890⟩, True.intro⟩, step364891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281997 : Forces 13 101 13 [1,8,11,7,0,6,4,0,0,12,2,3] [] Required := by
  refine priced 10002 [(714,p 0x194c941c420c3c72902946),(715,p 0xca64a0e21061e3148),(1428,p 0x1344841c294a)] ?_
  decide +kernel

theorem step193503 : Forces 13 101 12 [1,8,11,7,0,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step281993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281994⟩, True.intro⟩, True.intro⟩, step281995⟩, step281996⟩, step281997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281998 : Forces 13 101 13 [1,8,0,7,11,6,4,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step281999 : Forces 13 101 13 [1,8,12,7,11,6,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step282000 : Forces 13 101 13 [1,8,0,7,11,6,4,12,0,0,2,3] [] Required := by
  refine priced 9999 [(1333,p 0x32c92940949c4a4c2c418820c2),(667,p 0x6494a418c6)] ?_
  decide +kernel

theorem step282001 : Forces 13 101 13 [1,8,0,7,11,6,4,0,12,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a2c418820c2),(417,p 0x3262924c941c420c24418820c2),(417,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step282002 : Forces 13 101 13 [1,8,0,7,11,6,4,0,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193504 : Forces 13 101 12 [1,8,0,7,11,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step281998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282000⟩, step282001⟩, step282002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282003 : Forces 13 101 13 [1,8,0,7,0,6,4,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step282004 : Forces 13 101 13 [1,8,12,7,0,6,4,11,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step364892 : Forces 13 101 14 [1,8,0,7,12,6,4,11,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step364893 : Forces 13 101 14 [1,8,13,7,12,6,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step364894 : Forces 13 101 14 [1,8,0,7,12,6,4,11,13,0,2,3] [] Required := by
  refine priced 10005 [(444,p 0x19314918a40c51c628c44718838c2),(223,p 0x19314918a40c51c628c3c618830c2)] ?_
  decide +kernel

theorem step364895 : Forces 13 101 14 [1,8,0,7,12,6,4,11,0,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step282005 : Forces 13 101 13 [1,8,0,7,12,6,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step364892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364894⟩, step364895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364896 : Forces 13 101 14 [1,8,0,7,0,6,4,11,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364897 : Forces 13 101 14 [1,8,13,7,0,6,4,11,12,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step364898 : Forces 13 101 14 [1,8,0,7,13,6,4,11,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step364899 : Forces 13 101 14 [1,8,0,7,0,6,4,11,12,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step282006 : Forces 13 101 13 [1,8,0,7,0,6,4,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step364896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364897⟩, True.intro⟩, step364898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282007 : Forces 13 101 13 [1,8,0,7,0,6,4,11,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step193505 : Forces 13 101 12 [1,8,0,7,0,6,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step282003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282004⟩, True.intro⟩, step282005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282006⟩, step282007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282008 : Forces 13 101 13 [1,8,0,7,0,6,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step364900 : Forces 13 101 14 [1,8,12,7,0,6,4,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364901 : Forces 13 101 14 [1,8,12,7,13,6,4,0,11,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step364902 : Forces 13 101 14 [1,8,12,7,0,6,4,13,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step364903 : Forces 13 101 14 [1,8,12,7,0,6,4,0,11,13,2,3] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e3148)] ?_
  decide +kernel

theorem step282009 : Forces 13 101 13 [1,8,12,7,0,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step364900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364901⟩, True.intro⟩, True.intro⟩, step364902⟩, True.intro⟩, step364903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364904 : Forces 13 101 14 [1,8,0,7,12,6,4,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364905 : Forces 13 101 14 [1,8,13,7,12,6,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step364906 : Forces 13 101 14 [1,8,0,7,12,6,4,13,11,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32629224418820c2)] ?_
  decide +kernel

theorem step364907 : Forces 13 101 14 [1,8,0,7,12,6,4,0,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step282010 : Forces 13 101 13 [1,8,0,7,12,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step364904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364906⟩, True.intro⟩, step364907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364908 : Forces 13 101 14 [1,8,0,7,0,6,4,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364909 : Forces 13 101 14 [1,8,13,7,0,6,4,12,11,0,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step364910 : Forces 13 101 14 [1,8,0,7,13,6,4,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step412088 : Forces 13 101 15 [1,8,0,7,0,6,4,12,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step412089 : Forces 13 101 15 [1,8,14,7,0,6,4,12,11,13,2,3] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step412090 : Forces 13 101 15 [1,8,0,7,14,6,4,12,11,13,2,3] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step364911 : Forces 13 101 14 [1,8,0,7,0,6,4,12,11,13,2,3] [] Required := by
  refine splitGap ?_ step412088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412089⟩, True.intro⟩, step412090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282011 : Forces 13 101 13 [1,8,0,7,0,6,4,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step364908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364909⟩, True.intro⟩, step364910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364912 : Forces 13 101 14 [1,8,0,7,0,6,4,0,11,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step364913 : Forces 13 101 14 [1,8,13,7,0,6,4,0,11,12,2,3] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step364914 : Forces 13 101 14 [1,8,0,7,13,6,4,0,11,12,2,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step364915 : Forces 13 101 14 [1,8,0,7,0,6,4,13,11,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step282012 : Forces 13 101 13 [1,8,0,7,0,6,4,0,11,12,2,3] [] Required := by
  refine splitGap ?_ step364912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364913⟩, True.intro⟩, step364914⟩, True.intro⟩, True.intro⟩, step364915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193506 : Forces 13 101 12 [1,8,0,7,0,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step282008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282009⟩, True.intro⟩, step282010⟩, True.intro⟩, True.intro⟩, step282011⟩, True.intro⟩, step282012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282013 : Forces 13 101 13 [1,8,0,7,0,6,4,0,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step412091 : Forces 13 101 15 [1,8,12,7,0,6,4,0,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x65925071283111ca40a51852882942),(1,p 0xca64a0e21061e3148),(1,p 0x4d321071a2948)] ?_
  decide +kernel

theorem step412092 : Forces 13 101 15 [1,8,12,7,14,6,4,0,0,11,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step435780 : Forces 13 101 16 [1,8,12,7,0,6,4,14,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step435781 : Forces 13 101 16 [1,8,12,7,15,6,4,14,0,11,2,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step435782 : Forces 13 101 16 [1,8,12,7,0,6,4,14,15,11,2,3] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step412093 : Forces 13 101 15 [1,8,12,7,0,6,4,14,0,11,2,3] [] Required := by
  refine splitGap ?_ step435780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412094 : Forces 13 101 15 [1,8,12,7,0,6,4,0,14,11,2,3] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step364916 : Forces 13 101 14 [1,8,12,7,0,6,4,0,0,11,2,3] [] Required := by
  refine splitGap ?_ step412091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412092⟩, True.intro⟩, True.intro⟩, step412093⟩, step412094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282014 : Forces 13 101 13 [1,8,12,7,0,6,4,0,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step364916
  decide +kernel

theorem step282015 : Forces 13 101 13 [1,8,0,7,12,6,4,0,0,11,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x194c941c420c24418820c2),(1428,p 0x1344841c18c6)] ?_
  decide +kernel

theorem step282016 : Forces 13 101 13 [1,8,0,7,0,6,4,12,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step412095 : Forces 13 101 15 [1,8,0,7,0,6,4,0,12,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step412096 : Forces 13 101 15 [1,8,14,7,0,6,4,0,12,11,2,3] [] Required := by
  refine collision 0 3 8 10 23 ?_
  decide +kernel

theorem step412097 : Forces 13 101 15 [1,8,0,7,14,6,4,0,12,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x4c941c420c24418820c2)] ?_
  decide +kernel

theorem step435783 : Forces 13 101 16 [1,8,0,7,0,6,4,14,12,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step435784 : Forces 13 101 16 [1,8,15,7,0,6,4,14,12,11,2,3] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step435785 : Forces 13 101 16 [1,8,0,7,15,6,4,14,12,11,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step412098 : Forces 13 101 15 [1,8,0,7,0,6,4,14,12,11,2,3] [] Required := by
  refine splitGap ?_ step435783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435784⟩, True.intro⟩, step435785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364917 : Forces 13 101 14 [1,8,0,7,0,6,4,0,12,11,2,3] [] Required := by
  refine splitGap ?_ step412095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412096⟩, True.intro⟩, step412097⟩, True.intro⟩, True.intro⟩, step412098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282017 : Forces 13 101 13 [1,8,0,7,0,6,4,0,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step364917
  decide +kernel

theorem step193507 : Forces 13 101 12 [1,8,0,7,0,6,4,0,0,11,2,3] [] Required := by
  refine splitGap ?_ step282013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282014⟩, True.intro⟩, step282015⟩, True.intro⟩, True.intro⟩, step282016⟩, step282017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121383 : Forces 13 101 11 [1,8,0,7,0,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step193502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193503⟩, True.intro⟩, step193504⟩, True.intro⟩, True.intro⟩, step193505⟩, step193506⟩, step193507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66197 : Forces 13 101 10 [1,8,0,7,0,6,4,0,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step121383
  decide +kernel

theorem step31247 : Forces 13 101 9 [1,8,0,7,0,6,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66197
  decide +kernel

theorem step66198 : Forces 13 101 10 [1,0,8,7,0,6,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step66199 : Forces 13 101 10 [1,9,8,7,0,6,4,0,0,0,2,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step66200 : Forces 13 101 10 [1,0,8,7,9,6,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step193508 : Forces 13 101 12 [1,0,8,7,0,6,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step193509 : Forces 13 101 12 [1,11,8,7,0,6,4,9,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step193510 : Forces 13 101 12 [1,0,8,7,11,6,4,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step193511 : Forces 13 101 12 [1,0,8,7,0,6,4,9,11,0,2,3] [] Required := by
  refine priced 9998 [(222,p 0xc98a48c520628e314626494820a31e3882),(1111,p 0xc98a48f18a4122082),(334,p 0xa1082)] ?_
  decide +kernel

theorem step193512 : Forces 13 101 12 [1,0,8,7,0,6,4,9,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121384 : Forces 13 101 11 [1,0,8,7,0,6,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step193508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step193509⟩, True.intro⟩, True.intro⟩, step193510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193511⟩, step193512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66201 : Forces 13 101 10 [1,0,8,7,0,6,4,9,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step121384
  decide +kernel

theorem step66202 : Forces 13 101 10 [1,0,8,7,0,6,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step66203 : Forces 13 101 10 [1,0,8,7,0,6,4,0,0,9,2,3] [] Required := by
  refine priced 9999 [(217,p 0xcb2520e250622394818a3122082),(218,p 0xcb24a0e25061e394818a3122082),(869,p 0xca6420e21061e314814a3122082),(1087,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step31248 : Forces 13 101 9 [1,0,8,7,0,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step66198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66199⟩, True.intro⟩, True.intro⟩, step66200⟩, True.intro⟩, True.intro⟩, step66201⟩, step66202⟩, step66203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31249 : Forces 13 101 9 [1,0,0,7,8,6,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step66204 : Forces 13 101 10 [1,0,0,7,0,6,4,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step66205 : Forces 13 101 10 [1,9,0,7,0,6,4,8,0,0,2,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step66206 : Forces 13 101 10 [1,0,9,7,0,6,4,8,0,0,2,3] [] Required := by
  refine priced 10000 [(476,p 0x1964c4a0624e312626414820a31e3882),(953,p 0xca64a5014a50e1882),(238,p 0xa1082)] ?_
  decide +kernel

theorem step66207 : Forces 13 101 10 [1,0,0,7,9,6,4,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step66208 : Forces 13 101 10 [1,0,0,7,0,6,4,8,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step66209 : Forces 13 101 10 [1,0,0,7,0,6,4,8,0,9,2,3] [] Required := by
  refine priced 10006 [(385,p 0xc98940c49c624c4472906922082),(3269,p 0x12948629438a1082),(577,p 0x94a438a1082)] ?_
  decide +kernel

theorem step31250 : Forces 13 101 9 [1,0,0,7,0,6,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step66204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66205⟩, step66206⟩, True.intro⟩, step66207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66208⟩, step66209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31251 : Forces 13 101 9 [1,0,0,7,0,6,4,0,8,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step31252 : Forces 13 101 9 [1,0,0,7,0,6,4,0,0,8,2,3] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step14188 : Forces 13 101 8 [1,0,0,7,0,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step31246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31247⟩, step31248⟩, True.intro⟩, step31249⟩, True.intro⟩, True.intro⟩, step31250⟩, step31251⟩, step31252⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
