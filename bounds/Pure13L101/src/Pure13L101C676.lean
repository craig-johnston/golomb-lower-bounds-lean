import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30764 : Forces 13 101 9 [1,0,0,0,4,7,6,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c21051e5962882),(1,p 0x32ca64a0e21061a4922082),(1,p 0x194d321071638e1882)] ?_
  decide +kernel

theorem step119868 : Forces 13 101 11 [1,8,0,0,4,7,6,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step119869 : Forces 13 101 11 [1,8,10,0,4,7,6,0,0,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x5d344841c2908)] ?_
  decide +kernel

theorem step119870 : Forces 13 101 11 [1,8,0,10,4,7,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(196,p 0x19659310712830941442083c618830c2),(980,p 0xcb29928388418420a2c418820c2),(589,p 0x65344841c18c6)] ?_
  decide +kernel

theorem step119871 : Forces 13 101 11 [1,8,0,0,4,7,6,10,0,0,2,3] [] Required := by
  refine priced 9999 [(64,p 0x1964c4a0624e312618929344818840c2),(254,p 0x1964c4a0624e312616929344818840c2),(64,p 0x1964c4a0624e31261692933c618830c2),(1147,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step278713 : Forces 13 101 13 [1,8,0,0,4,7,6,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step411095 : Forces 13 101 15 [1,8,12,0,4,7,6,0,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step435376 : Forces 13 101 16 [1,8,12,14,4,7,6,0,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step435377 : Forces 13 101 16 [1,8,12,14,4,7,6,15,10,0,2,3] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step435378 : Forces 13 101 16 [1,8,12,14,4,7,6,0,10,15,2,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step411096 : Forces 13 101 15 [1,8,12,14,4,7,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step435376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435377⟩, True.intro⟩, step435378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411097 : Forces 13 101 15 [1,8,12,0,4,7,6,14,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step411098 : Forces 13 101 15 [1,8,12,0,4,7,6,0,10,14,2,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] ?_
  decide +kernel

theorem step362964 : Forces 13 101 14 [1,8,12,0,4,7,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step411095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411097⟩, True.intro⟩, step411098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278714 : Forces 13 101 13 [1,8,12,0,4,7,6,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step362964
  decide +kernel

theorem step278715 : Forces 13 101 13 [1,8,0,12,4,7,6,0,10,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928388418420a2c418820c2),(834,p 0x64c5249928388418420a2c318818c2)] ?_
  decide +kernel

theorem step411099 : Forces 13 101 15 [1,8,0,0,4,7,6,12,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step411100 : Forces 13 101 15 [1,8,14,0,4,7,6,12,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step411101 : Forces 13 101 15 [1,8,0,14,4,7,6,12,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step411102 : Forces 13 101 15 [1,8,0,0,4,7,6,12,10,14,2,3] [] Required := by
  refine collision 4 8 8 12 29 ?_
  decide +kernel

theorem step362965 : Forces 13 101 14 [1,8,0,0,4,7,6,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step411099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411100⟩, step411101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278716 : Forces 13 101 13 [1,8,0,0,4,7,6,12,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step362965
  decide +kernel

theorem step278717 : Forces 13 101 13 [1,8,0,0,4,7,6,0,10,12,2,3] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step190803 : Forces 13 101 12 [1,8,0,0,4,7,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step278713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278714⟩, step278715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278716⟩, True.intro⟩, step278717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119872 : Forces 13 101 11 [1,8,0,0,4,7,6,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step190803
  decide +kernel

theorem step119873 : Forces 13 101 11 [1,8,0,0,4,7,6,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step65160 : Forces 13 101 10 [1,8,0,0,4,7,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119869⟩, step119870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119871⟩, step119872⟩, step119873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30765 : Forces 13 101 9 [1,8,0,0,4,7,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65160
  decide +kernel

theorem step65161 : Forces 13 101 10 [1,0,8,0,4,7,6,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step65162 : Forces 13 101 10 [1,9,8,0,4,7,6,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step65163 : Forces 13 101 10 [1,0,8,9,4,7,6,0,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step65164 : Forces 13 101 10 [1,0,8,0,4,7,6,9,0,0,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x657252812938d14830e1882),(555,p 0x32992940b10830e1882),(556,p 0x25290a1082)] ?_
  decide +kernel

theorem step119874 : Forces 13 101 11 [1,0,8,0,4,7,6,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step119875 : Forces 13 101 11 [1,10,8,0,4,7,6,0,9,0,2,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step119876 : Forces 13 101 11 [1,0,8,10,4,7,6,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step119877 : Forces 13 101 11 [1,0,8,0,4,7,6,10,9,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119878 : Forces 13 101 11 [1,0,8,0,4,7,6,0,9,10,2,3] [] Required := by
  refine priced 10000 [(357,p 0x32620e250610828f1c83162882),(893,p 0x13210710830b14830e1882),(893,p 0x890838910830e1882)] ?_
  decide +kernel

theorem step65165 : Forces 13 101 10 [1,0,8,0,4,7,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step119874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119875⟩, True.intro⟩, step119876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119877⟩, True.intro⟩, step119878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65166 : Forces 13 101 10 [1,0,8,0,4,7,6,0,0,9,2,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step30766 : Forces 13 101 9 [1,0,8,0,4,7,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65162⟩, True.intro⟩, step65163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65164⟩, step65165⟩, step65166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30767 : Forces 13 101 9 [1,0,0,8,4,7,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step30768 : Forces 13 101 9 [1,0,0,0,4,7,6,8,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step65167 : Forces 13 101 10 [1,0,0,0,4,7,6,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step278718 : Forces 13 101 13 [1,9,0,0,4,7,6,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step411103 : Forces 13 101 15 [1,9,12,0,4,7,6,0,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step435379 : Forces 13 101 16 [1,9,12,14,4,7,6,0,8,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step435380 : Forces 13 101 16 [1,9,12,14,4,7,6,15,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step435381 : Forces 13 101 16 [1,9,12,14,4,7,6,0,8,15,2,3] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step411104 : Forces 13 101 15 [1,9,12,14,4,7,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step435379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435380⟩, True.intro⟩, step435381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411105 : Forces 13 101 15 [1,9,12,0,4,7,6,14,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step411106 : Forces 13 101 15 [1,9,12,0,4,7,6,0,8,14,2,3] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step362966 : Forces 13 101 14 [1,9,12,0,4,7,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step411103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411105⟩, True.intro⟩, step411106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278719 : Forces 13 101 13 [1,9,12,0,4,7,6,0,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step362966
  decide +kernel

theorem step278720 : Forces 13 101 13 [1,9,0,12,4,7,6,0,8,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928388418420a2c418820c2),(834,p 0x64c5249928388418420a2c318818c2)] ?_
  decide +kernel

theorem step278721 : Forces 13 101 13 [1,9,0,0,4,7,6,12,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0xc98a48f2c318818c2)] ?_
  decide +kernel

theorem step278722 : Forces 13 101 13 [1,9,0,0,4,7,6,0,8,12,2,3] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step190804 : Forces 13 101 12 [1,9,0,0,4,7,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step278718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278719⟩, step278720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278721⟩, True.intro⟩, step278722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119879 : Forces 13 101 11 [1,9,0,0,4,7,6,0,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step190804
  decide +kernel

theorem step65168 : Forces 13 101 10 [1,9,0,0,4,7,6,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119879
  decide +kernel

theorem step119880 : Forces 13 101 11 [1,0,9,0,4,7,6,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step119881 : Forces 13 101 11 [1,10,9,0,4,7,6,0,8,0,2,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step119882 : Forces 13 101 11 [1,0,9,10,4,7,6,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step119883 : Forces 13 101 11 [1,0,9,0,4,7,6,10,8,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119884 : Forces 13 101 11 [1,0,9,0,4,7,6,0,8,10,2,3] [] Required := by
  refine priced 10000 [(357,p 0x32620e250610828f1c83162882),(893,p 0x13210710830b14830e1882),(893,p 0x890838910830e1882)] ?_
  decide +kernel

theorem step65169 : Forces 13 101 10 [1,0,9,0,4,7,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step119880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119881⟩, True.intro⟩, step119882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119883⟩, True.intro⟩, step119884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65170 : Forces 13 101 10 [1,0,0,9,4,7,6,0,8,0,2,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step65171 : Forces 13 101 10 [1,0,0,0,4,7,6,9,8,0,2,3] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step65172 : Forces 13 101 10 [1,0,0,0,4,7,6,0,8,9,2,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step30769 : Forces 13 101 9 [1,0,0,0,4,7,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step65167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65168⟩, step65169⟩, step65170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65171⟩, True.intro⟩, step65172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30770 : Forces 13 101 9 [1,0,0,0,4,7,6,0,0,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step14075 : Forces 13 101 8 [1,0,0,0,4,7,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30765⟩, step30766⟩, step30767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30768⟩, step30769⟩, step30770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30771 : Forces 13 101 9 [1,0,0,0,4,0,6,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step119885 : Forces 13 101 11 [1,8,0,0,4,0,6,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step190805 : Forces 13 101 12 [1,8,10,0,4,0,6,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step278723 : Forces 13 101 13 [1,8,10,11,4,0,6,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step278724 : Forces 13 101 13 [1,8,10,11,4,12,6,7,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step278725 : Forces 13 101 13 [1,8,10,11,4,0,6,7,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step445617 : Forces 13 101 17 [1,8,10,11,4,0,6,7,0,12,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step445618 : Forces 13 101 17 [1,8,10,11,4,16,6,7,0,12,2,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step445619 : Forces 13 101 17 [1,8,10,11,4,0,6,7,16,12,2,3] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step435382 : Forces 13 101 16 [1,8,10,11,4,0,6,7,0,12,2,3] [] Required := by
  refine splitGap ?_ step445617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445618⟩, True.intro⟩, True.intro⟩, step445619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411107 : Forces 13 101 15 [1,8,10,11,4,0,6,7,0,12,2,3] [] Required := by
  refine advance 3 5 ?_ step435382
  decide +kernel

theorem step362967 : Forces 13 101 14 [1,8,10,11,4,0,6,7,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step411107
  decide +kernel

theorem step278726 : Forces 13 101 13 [1,8,10,11,4,0,6,7,0,12,2,3] [] Required := by
  refine advance 6 8 ?_ step362967
  decide +kernel

theorem step190806 : Forces 13 101 12 [1,8,10,11,4,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step278723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278724⟩, True.intro⟩, True.intro⟩, step278725⟩, step278726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278727 : Forces 13 101 13 [1,8,10,0,4,11,6,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step278728 : Forces 13 101 13 [1,8,10,12,4,11,6,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step278729 : Forces 13 101 13 [1,8,10,0,4,11,6,7,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step278730 : Forces 13 101 13 [1,8,10,0,4,11,6,7,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190807 : Forces 13 101 12 [1,8,10,0,4,11,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step278727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278729⟩, step278730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190808 : Forces 13 101 12 [1,8,10,0,4,0,6,7,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step190809 : Forces 13 101 12 [1,8,10,0,4,0,6,7,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step119886 : Forces 13 101 11 [1,8,10,0,4,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step190805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190806⟩, True.intro⟩, step190807⟩, True.intro⟩, True.intro⟩, step190808⟩, step190809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190810 : Forces 13 101 12 [1,8,0,10,4,0,6,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step278731 : Forces 13 101 13 [1,8,11,10,4,0,6,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step278732 : Forces 13 101 13 [1,8,11,10,4,12,6,7,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step278733 : Forces 13 101 13 [1,8,11,10,4,0,6,7,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step278734 : Forces 13 101 13 [1,8,11,10,4,0,6,7,0,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190811 : Forces 13 101 12 [1,8,11,10,4,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step278731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278732⟩, True.intro⟩, True.intro⟩, step278733⟩, step278734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190812 : Forces 13 101 12 [1,8,0,10,4,11,6,7,0,0,2,3] [] Required := by
  refine priced 10004 [(667,p 0x65931281693894984a4a3c618830c2),(1333,p 0x5c94a418c6)] ?_
  decide +kernel

theorem step190813 : Forces 13 101 12 [1,8,0,10,4,0,6,7,11,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step190814 : Forces 13 101 12 [1,8,0,10,4,0,6,7,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step119887 : Forces 13 101 11 [1,8,0,10,4,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step190810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190811⟩, True.intro⟩, True.intro⟩, step190812⟩, True.intro⟩, True.intro⟩, step190813⟩, step190814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119888 : Forces 13 101 11 [1,8,0,0,4,10,6,7,0,0,2,3] [] Required := by
  refine priced 10006 [(370,p 0x1964c4a0624e25261292913c618830c2),(186,p 0x1964c4a0624e252612929134518828c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step119889 : Forces 13 101 11 [1,8,0,0,4,0,6,7,10,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step190815 : Forces 13 101 12 [1,8,0,0,4,0,6,7,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step411108 : Forces 13 101 15 [1,8,11,0,4,0,6,7,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step445620 : Forces 13 101 17 [1,8,11,14,4,0,6,7,0,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step445621 : Forces 13 101 17 [1,8,11,14,4,16,6,7,0,10,2,3] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step445622 : Forces 13 101 17 [1,8,11,14,4,0,6,7,16,10,2,3] [] Required := by
  refine collision 0 5 7 12 38 ?_
  decide +kernel

theorem step435383 : Forces 13 101 16 [1,8,11,14,4,0,6,7,0,10,2,3] [] Required := by
  refine splitGap ?_ step445620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445621⟩, True.intro⟩, True.intro⟩, step445622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411109 : Forces 13 101 15 [1,8,11,14,4,0,6,7,0,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435383
  decide +kernel

theorem step411110 : Forces 13 101 15 [1,8,11,0,4,14,6,7,0,10,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step445623 : Forces 13 101 17 [1,8,11,0,4,0,6,7,14,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step445624 : Forces 13 101 17 [1,8,11,16,4,0,6,7,14,10,2,3] [] Required := by
  refine collision 0 4 7 12 36 ?_
  decide +kernel

theorem step445625 : Forces 13 101 17 [1,8,11,0,4,16,6,7,14,10,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step435384 : Forces 13 101 16 [1,8,11,0,4,0,6,7,14,10,2,3] [] Required := by
  refine splitGap ?_ step445623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445624⟩, True.intro⟩, step445625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411111 : Forces 13 101 15 [1,8,11,0,4,0,6,7,14,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435384
  decide +kernel

theorem step362968 : Forces 13 101 14 [1,8,11,0,4,0,6,7,0,10,2,3] [] Required := by
  refine splitGap ?_ step411108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411109⟩, True.intro⟩, step411110⟩, True.intro⟩, True.intro⟩, step411111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278735 : Forces 13 101 13 [1,8,11,0,4,0,6,7,0,10,2,3] [] Required := by
  refine advance 6 8 ?_ step362968
  decide +kernel

theorem step190816 : Forces 13 101 12 [1,8,11,0,4,0,6,7,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step278735
  decide +kernel

theorem step190817 : Forces 13 101 12 [1,8,0,11,4,0,6,7,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step190818 : Forces 13 101 12 [1,8,0,0,4,11,6,7,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step190819 : Forces 13 101 12 [1,8,0,0,4,0,6,7,11,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step119890 : Forces 13 101 11 [1,8,0,0,4,0,6,7,0,10,2,3] [] Required := by
  refine splitGap ?_ step190815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190816⟩, step190817⟩, True.intro⟩, step190818⟩, True.intro⟩, True.intro⟩, step190819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65173 : Forces 13 101 10 [1,8,0,0,4,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step119885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119886⟩, step119887⟩, True.intro⟩, step119888⟩, True.intro⟩, True.intro⟩, step119889⟩, step119890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30772 : Forces 13 101 9 [1,8,0,0,4,0,6,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65173
  decide +kernel

theorem step65174 : Forces 13 101 10 [1,0,8,0,4,0,6,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step190820 : Forces 13 101 12 [1,9,8,0,4,0,6,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step278736 : Forces 13 101 13 [1,9,8,11,4,0,6,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step278737 : Forces 13 101 13 [1,9,8,11,4,12,6,7,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step278738 : Forces 13 101 13 [1,9,8,11,4,0,6,7,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step278739 : Forces 13 101 13 [1,9,8,11,4,0,6,7,0,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step190821 : Forces 13 101 12 [1,9,8,11,4,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step278736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278737⟩, True.intro⟩, True.intro⟩, step278738⟩, step278739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190822 : Forces 13 101 12 [1,9,8,0,4,11,6,7,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step190823 : Forces 13 101 12 [1,9,8,0,4,0,6,7,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step190824 : Forces 13 101 12 [1,9,8,0,4,0,6,7,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step119891 : Forces 13 101 11 [1,9,8,0,4,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step190820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190821⟩, True.intro⟩, step190822⟩, True.intro⟩, True.intro⟩, step190823⟩, step190824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65175 : Forces 13 101 10 [1,9,8,0,4,0,6,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119891
  decide +kernel

theorem step65176 : Forces 13 101 10 [1,0,8,9,4,0,6,7,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step65177 : Forces 13 101 10 [1,0,8,0,4,9,6,7,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step65178 : Forces 13 101 10 [1,0,8,0,4,0,6,7,9,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step119892 : Forces 13 101 11 [1,0,8,0,4,0,6,7,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step119893 : Forces 13 101 11 [1,10,8,0,4,0,6,7,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step119894 : Forces 13 101 11 [1,0,8,10,4,0,6,7,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step119895 : Forces 13 101 11 [1,0,8,0,4,10,6,7,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step119896 : Forces 13 101 11 [1,0,8,0,4,0,6,7,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step65179 : Forces 13 101 10 [1,0,8,0,4,0,6,7,0,9,2,3] [] Required := by
  refine splitGap ?_ step119892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119893⟩, True.intro⟩, step119894⟩, True.intro⟩, step119895⟩, True.intro⟩, True.intro⟩, step119896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30773 : Forces 13 101 9 [1,0,8,0,4,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step65174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65175⟩, True.intro⟩, step65176⟩, True.intro⟩, step65177⟩, True.intro⟩, True.intro⟩, step65178⟩, step65179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30774 : Forces 13 101 9 [1,0,0,8,4,0,6,7,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step30775 : Forces 13 101 9 [1,0,0,0,4,8,6,7,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step30776 : Forces 13 101 9 [1,0,0,0,4,0,6,7,8,0,2,3] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step30777 : Forces 13 101 9 [1,0,0,0,4,0,6,7,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step14076 : Forces 13 101 8 [1,0,0,0,4,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step30771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30772⟩, step30773⟩, step30774⟩, True.intro⟩, step30775⟩, True.intro⟩, True.intro⟩, step30776⟩, step30777⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
