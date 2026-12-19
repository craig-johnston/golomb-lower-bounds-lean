import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31253 : Forces 13 101 9 [1,0,0,0,7,6,4,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c21051e5962882),(1,p 0x32ca64a0e21061a4922082),(1,p 0x194d321071638e1882)] ?_
  decide +kernel

theorem step193513 : Forces 13 101 12 [1,8,0,0,7,6,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step193514 : Forces 13 101 12 [1,8,11,0,7,6,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x329a6420e2106162106),(1666,p 0x194d12107162106)] ?_
  decide +kernel

theorem step193515 : Forces 13 101 12 [1,8,0,11,7,6,4,0,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xcb29928389418420a2c418820c2),(1,p 0x6574c841c420c24318818c2)] ?_
  decide +kernel

theorem step193516 : Forces 13 101 12 [1,8,0,0,7,6,4,11,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step282018 : Forces 13 101 13 [1,8,0,0,7,6,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step412099 : Forces 13 101 15 [1,8,12,0,7,6,4,0,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step412100 : Forces 13 101 15 [1,8,12,14,7,6,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step435786 : Forces 13 101 16 [1,8,12,0,7,6,4,14,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435787 : Forces 13 101 16 [1,8,12,15,7,6,4,14,11,0,2,3] [] Required := by
  refine collision 1 4 5 9 35 ?_
  decide +kernel

theorem step435788 : Forces 13 101 16 [1,8,12,0,7,6,4,14,11,15,2,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step412101 : Forces 13 101 15 [1,8,12,0,7,6,4,14,11,0,2,3] [] Required := by
  refine splitGap ?_ step435786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412102 : Forces 13 101 15 [1,8,12,0,7,6,4,0,11,14,2,3] [] Required := by
  refine priced 2 [(1,p 0x44841c2908)] ?_
  decide +kernel

theorem step364918 : Forces 13 101 14 [1,8,12,0,7,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step412099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412101⟩, True.intro⟩, step412102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282019 : Forces 13 101 13 [1,8,12,0,7,6,4,0,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step364918
  decide +kernel

theorem step282020 : Forces 13 101 13 [1,8,0,12,7,6,4,0,11,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928388418420a2c418820c2),(834,p 0x64c5249928388418420a2c318818c2)] ?_
  decide +kernel

theorem step282021 : Forces 13 101 13 [1,8,0,0,7,6,4,12,11,0,2,3] [] Required := by
  refine priced 6 [(1,p 0xc98a48f2c318818c2)] ?_
  decide +kernel

theorem step282022 : Forces 13 101 13 [1,8,0,0,7,6,4,0,11,12,2,3] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step193517 : Forces 13 101 12 [1,8,0,0,7,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step282018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282019⟩, step282020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282021⟩, True.intro⟩, step282022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193518 : Forces 13 101 12 [1,8,0,0,7,6,4,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step121385 : Forces 13 101 11 [1,8,0,0,7,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step193513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193514⟩, step193515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193516⟩, step193517⟩, step193518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66210 : Forces 13 101 10 [1,8,0,0,7,6,4,0,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step121385
  decide +kernel

theorem step31254 : Forces 13 101 9 [1,8,0,0,7,6,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66210
  decide +kernel

theorem step66211 : Forces 13 101 10 [1,0,8,0,7,6,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step66212 : Forces 13 101 10 [1,9,8,0,7,6,4,0,0,0,2,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step66213 : Forces 13 101 10 [1,0,8,9,7,6,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 17 ?_
  decide +kernel

theorem step66214 : Forces 13 101 10 [1,0,8,0,7,6,4,9,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step193519 : Forces 13 101 12 [1,0,8,0,7,6,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step412103 : Forces 13 101 15 [1,11,8,0,7,6,4,0,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step412104 : Forces 13 101 15 [1,11,8,14,7,6,4,0,9,0,2,3] [] Required := by
  refine priced 20 [(2,p 0x64c524a928389418420a),(1,p 0x3262924c841c420c)] ?_
  decide +kernel

theorem step412105 : Forces 13 101 15 [1,11,8,0,7,6,4,14,9,0,2,3] [] Required := by
  refine priced 10005 [(286,p 0x19314918a40b51c88e41862083102),(1143,p 0x1931491a2906)] ?_
  decide +kernel

theorem step412106 : Forces 13 101 15 [1,11,8,0,7,6,4,0,9,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step364919 : Forces 13 101 14 [1,11,8,0,7,6,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step412103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412105⟩, True.intro⟩, step412106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282023 : Forces 13 101 13 [1,11,8,0,7,6,4,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step364919
  decide +kernel

theorem step193520 : Forces 13 101 12 [1,11,8,0,7,6,4,0,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step282023
  decide +kernel

theorem step193521 : Forces 13 101 12 [1,0,8,11,7,6,4,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step193522 : Forces 13 101 12 [1,0,8,0,7,6,4,11,9,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0xc98a48c520628e314616a29320831e3882),(689,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step193523 : Forces 13 101 12 [1,0,8,0,7,6,4,0,9,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step121386 : Forces 13 101 11 [1,0,8,0,7,6,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step193519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step193520⟩, True.intro⟩, step193521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193522⟩, True.intro⟩, step193523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66215 : Forces 13 101 10 [1,0,8,0,7,6,4,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step121386
  decide +kernel

theorem step66216 : Forces 13 101 10 [1,0,8,0,7,6,4,0,0,9,2,3] [] Required := by
  refine priced 9996 [(136,p 0xcb2620e310612829120831e3882),(637,p 0x653250710830d14830e1882),(227,p 0x653250710830b10830e1882),(636,p 0x5d1210710830b10830e1882),(591,p 0x26890838b10830e1882)] ?_
  decide +kernel

theorem step31255 : Forces 13 101 9 [1,0,8,0,7,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step66211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66212⟩, True.intro⟩, step66213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66214⟩, step66215⟩, step66216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31256 : Forces 13 101 9 [1,0,0,8,7,6,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step31257 : Forces 13 101 9 [1,0,0,0,7,6,4,8,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step31258 : Forces 13 101 9 [1,0,0,0,7,6,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c21051e5922082),(834,p 0x193149264a0e21061a48e1882),(833,p 0x38a1082)] ?_
  decide +kernel

theorem step31259 : Forces 13 101 9 [1,0,0,0,7,6,4,0,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step14189 : Forces 13 101 8 [1,0,0,0,7,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step31253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31254⟩, step31255⟩, step31256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31257⟩, step31258⟩, step31259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14190 : Forces 13 101 8 [1,0,0,0,0,6,4,7,0,0,2,3] [] Required := by
  refine priced 250 [(7,p 0x659312818938c4989a289a3082),(4,p 0x659312818938c4989a27962882),(12,p 0x32992940949c79648e1882),(5,p 0x194c94a069248e1882),(17,p 0x5c94a459238a1082),(23,p 0x1238a1082)] ?_
  decide +kernel

theorem step31260 : Forces 13 101 9 [1,0,0,0,0,6,4,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step193524 : Forces 13 101 12 [1,8,0,0,0,6,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step282024 : Forces 13 101 13 [1,8,11,0,0,6,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step364920 : Forces 13 101 14 [1,8,11,12,0,6,4,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364921 : Forces 13 101 14 [1,8,11,12,13,6,4,0,7,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step364922 : Forces 13 101 14 [1,8,11,12,0,6,4,13,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step364923 : Forces 13 101 14 [1,8,11,12,0,6,4,0,7,13,2,3] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step282025 : Forces 13 101 13 [1,8,11,12,0,6,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step364920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364921⟩, True.intro⟩, True.intro⟩, step364922⟩, True.intro⟩, step364923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364924 : Forces 13 101 14 [1,8,11,0,12,6,4,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step412107 : Forces 13 101 15 [1,8,11,13,12,6,4,0,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step412108 : Forces 13 101 15 [1,8,11,13,12,6,4,14,7,0,2,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step412109 : Forces 13 101 15 [1,8,11,13,12,6,4,0,7,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step364925 : Forces 13 101 14 [1,8,11,13,12,6,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step412107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412108⟩, True.intro⟩, step412109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364926 : Forces 13 101 14 [1,8,11,0,12,6,4,13,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step364927 : Forces 13 101 14 [1,8,11,0,12,6,4,0,7,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step282026 : Forces 13 101 13 [1,8,11,0,12,6,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step364924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364926⟩, True.intro⟩, step364927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282027 : Forces 13 101 13 [1,8,11,0,0,6,4,12,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step282028 : Forces 13 101 13 [1,8,11,0,0,6,4,0,7,12,2,3] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step193525 : Forces 13 101 12 [1,8,11,0,0,6,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step282024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282025⟩, step282026⟩, True.intro⟩, True.intro⟩, step282027⟩, True.intro⟩, step282028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282029 : Forces 13 101 13 [1,8,0,11,0,6,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step364928 : Forces 13 101 14 [1,8,12,11,0,6,4,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364929 : Forces 13 101 14 [1,8,12,11,13,6,4,0,7,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step364930 : Forces 13 101 14 [1,8,12,11,0,6,4,13,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step364931 : Forces 13 101 14 [1,8,12,11,0,6,4,0,7,13,2,3] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step282030 : Forces 13 101 13 [1,8,12,11,0,6,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step364928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364929⟩, True.intro⟩, True.intro⟩, step364930⟩, True.intro⟩, step364931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364932 : Forces 13 101 14 [1,8,0,11,12,6,4,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364933 : Forces 13 101 14 [1,8,13,11,12,6,4,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step364934 : Forces 13 101 14 [1,8,0,11,12,6,4,13,7,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step364935 : Forces 13 101 14 [1,8,0,11,12,6,4,0,7,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step282031 : Forces 13 101 13 [1,8,0,11,12,6,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step364932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364934⟩, True.intro⟩, step364935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364936 : Forces 13 101 14 [1,8,0,11,0,6,4,12,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364937 : Forces 13 101 14 [1,8,13,11,0,6,4,12,7,0,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step364938 : Forces 13 101 14 [1,8,0,11,13,6,4,12,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step364939 : Forces 13 101 14 [1,8,0,11,0,6,4,12,7,13,2,3] [] Required := by
  refine collision 5 8 8 11 22 ?_
  decide +kernel

theorem step282032 : Forces 13 101 13 [1,8,0,11,0,6,4,12,7,0,2,3] [] Required := by
  refine splitGap ?_ step364936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364937⟩, True.intro⟩, step364938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282033 : Forces 13 101 13 [1,8,0,11,0,6,4,0,7,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x264a0e21061e314824418820c2),(1,p 0x264a0e21061e314824318818c2)] ?_
  decide +kernel

theorem step193526 : Forces 13 101 12 [1,8,0,11,0,6,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step282029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282030⟩, True.intro⟩, step282031⟩, True.intro⟩, True.intro⟩, step282032⟩, True.intro⟩, step282033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282034 : Forces 13 101 13 [1,8,0,0,11,6,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step282035 : Forces 13 101 13 [1,8,12,0,11,6,4,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step364940 : Forces 13 101 14 [1,8,0,12,11,6,4,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364941 : Forces 13 101 14 [1,8,13,12,11,6,4,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step364942 : Forces 13 101 14 [1,8,0,12,11,6,4,13,7,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step364943 : Forces 13 101 14 [1,8,0,12,11,6,4,0,7,13,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c24418820c2),(1,p 0x4c941c420c24318818c2)] ?_
  decide +kernel

theorem step282036 : Forces 13 101 13 [1,8,0,12,11,6,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step364940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364942⟩, True.intro⟩, step364943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282037 : Forces 13 101 13 [1,8,0,0,11,6,4,12,7,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x64c5246290314718a3133c618830c2),(277,p 0xc98a48d24318818c2)] ?_
  decide +kernel

theorem step282038 : Forces 13 101 13 [1,8,0,0,11,6,4,0,7,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193527 : Forces 13 101 12 [1,8,0,0,11,6,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step282034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282035⟩, step282036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282037⟩, True.intro⟩, step282038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282039 : Forces 13 101 13 [1,8,0,0,0,6,4,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step282040 : Forces 13 101 13 [1,8,12,0,0,6,4,11,7,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step364944 : Forces 13 101 14 [1,8,0,12,0,6,4,11,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364945 : Forces 13 101 14 [1,8,13,12,0,6,4,11,7,0,2,3] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step364946 : Forces 13 101 14 [1,8,0,12,13,6,4,11,7,0,2,3] [] Required := by
  refine priced 9997 [(714,p 0x19314918a40c51c5a8c3c618830c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step364947 : Forces 13 101 14 [1,8,0,12,0,6,4,11,7,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step282041 : Forces 13 101 13 [1,8,0,12,0,6,4,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step364944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364945⟩, True.intro⟩, step364946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282042 : Forces 13 101 13 [1,8,0,0,12,6,4,11,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step282043 : Forces 13 101 13 [1,8,0,0,0,6,4,11,7,12,2,3] [] Required := by
  refine collision 5 8 8 11 21 ?_
  decide +kernel

theorem step193528 : Forces 13 101 12 [1,8,0,0,0,6,4,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step282039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282040⟩, step282041⟩, step282042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193529 : Forces 13 101 12 [1,8,0,0,0,6,4,0,7,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24318818c2)] ?_
  decide +kernel

theorem step121387 : Forces 13 101 11 [1,8,0,0,0,6,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193525⟩, step193526⟩, step193527⟩, True.intro⟩, True.intro⟩, step193528⟩, True.intro⟩, step193529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66217 : Forces 13 101 10 [1,8,0,0,0,6,4,0,7,0,2,3] [] Required := by
  refine advance 5 7 ?_ step121387
  decide +kernel

theorem step31261 : Forces 13 101 9 [1,8,0,0,0,6,4,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66217
  decide +kernel

theorem step66218 : Forces 13 101 10 [1,0,8,0,0,6,4,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step66219 : Forces 13 101 10 [1,9,8,0,0,6,4,0,7,0,2,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step66220 : Forces 13 101 10 [1,0,8,9,0,6,4,0,7,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step193530 : Forces 13 101 12 [1,0,8,0,9,6,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step193531 : Forces 13 101 12 [1,11,8,0,9,6,4,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step193532 : Forces 13 101 12 [1,0,8,11,9,6,4,0,7,0,2,3] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step193533 : Forces 13 101 12 [1,0,8,0,9,6,4,11,7,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step193534 : Forces 13 101 12 [1,0,8,0,9,6,4,0,7,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x13250710830f14830e1882),(1,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step121388 : Forces 13 101 11 [1,0,8,0,9,6,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step193531⟩, True.intro⟩, step193532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193533⟩, True.intro⟩, step193534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66221 : Forces 13 101 10 [1,0,8,0,9,6,4,0,7,0,2,3] [] Required := by
  refine advance 5 7 ?_ step121388
  decide +kernel

theorem step66222 : Forces 13 101 10 [1,0,8,0,0,6,4,9,7,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x19314918a40c51c528c4d11c83162882),(454,p 0x325a923cb1083122082),(909,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step66223 : Forces 13 101 10 [1,0,8,0,0,6,4,0,7,9,2,3] [] Required := by
  refine priced 9998 [(294,p 0x64a41c4a0c44f1883122082),(882,p 0x4c841c420c3cb10830e1882),(883,p 0x22420e34910830a1082),(588,p 0x421034910830a1082),(882,p 0x42102c910830a1082)] ?_
  decide +kernel

theorem step31262 : Forces 13 101 9 [1,0,8,0,0,6,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step66218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66219⟩, True.intro⟩, step66220⟩, step66221⟩, True.intro⟩, True.intro⟩, step66222⟩, True.intro⟩, step66223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31263 : Forces 13 101 9 [1,0,0,8,0,6,4,0,7,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step31264 : Forces 13 101 9 [1,0,0,0,8,6,4,0,7,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c21051e5922082),(834,p 0x193149264a0e21061a48e1882),(833,p 0x38a1082)] ?_
  decide +kernel

theorem step31265 : Forces 13 101 9 [1,0,0,0,0,6,4,8,7,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0x19314918a40b51c99e6922082),(1034,p 0x64c52479a4922082),(690,p 0x69238a1082)] ?_
  decide +kernel

theorem step31266 : Forces 13 101 9 [1,0,0,0,0,6,4,0,7,8,2,3] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step14191 : Forces 13 101 8 [1,0,0,0,0,6,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step31260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31261⟩, step31262⟩, step31263⟩, step31264⟩, True.intro⟩, True.intro⟩, step31265⟩, True.intro⟩, step31266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14192 : Forces 13 101 8 [1,0,0,0,0,6,4,0,0,7,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x32990838841879648e1882),(833,p 0x1344841c69648a1082),(833,p 0x1344841c59248a1082)] ?_
  decide +kernel

theorem step14193 : Forces 13 101 8 [1,0,0,0,0,0,4,6,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2625025272689e5962882),(1,p 0xcb24a5025272279a4922082),(1,p 0x65325281e69638e1882)] ?_
  decide +kernel

end Pure13L101
