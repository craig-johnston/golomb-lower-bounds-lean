import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42894 : Forces 13 101 9 [1,0,0,0,6,7,4,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c21051e5962882),(1,p 0x32ca64a0e21061a4922082),(1,p 0x194d321071638e1882)] ?_
  decide +kernel

theorem step151710 : Forces 13 101 11 [1,8,0,0,6,7,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step151711 : Forces 13 101 11 [1,8,10,0,6,7,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x19653250712830841478c41852082902),(2381,p 0x65344841c2908),(1905,p 0x264210),(2381,p 0x4a52)] ?_
  decide +kernel

theorem step151712 : Forces 13 101 11 [1,8,0,10,6,7,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(147,p 0x1965931071683094144a083c718838c2),(1029,p 0xcb29928388418420a2c418820c2),(589,p 0x65344841c18c6)] ?_
  decide +kernel

theorem step151713 : Forces 13 101 11 [1,8,0,0,6,7,4,10,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x1964c4a0624e312618929344718838c2),(5,p 0x32992940b1c318818c2),(2,p 0x25291618c6)] ?_
  decide +kernel

theorem step326219 : Forces 13 101 13 [1,8,0,0,6,7,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step427229 : Forces 13 101 15 [1,8,12,0,6,7,4,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step427230 : Forces 13 101 15 [1,8,12,14,6,7,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step442618 : Forces 13 101 16 [1,8,12,0,6,7,4,14,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442619 : Forces 13 101 16 [1,8,12,15,6,7,4,14,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step442620 : Forces 13 101 16 [1,8,12,0,6,7,4,14,10,15,3,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step427231 : Forces 13 101 15 [1,8,12,0,6,7,4,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step442618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427232 : Forces 13 101 15 [1,8,12,0,6,7,4,0,10,14,3,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step392378 : Forces 13 101 14 [1,8,12,0,6,7,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step427229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427231⟩, True.intro⟩, step427232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326220 : Forces 13 101 13 [1,8,12,0,6,7,4,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step392378
  decide +kernel

theorem step427233 : Forces 13 101 15 [1,8,0,12,6,7,4,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step442621 : Forces 13 101 16 [1,8,14,12,6,7,4,0,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442622 : Forces 13 101 16 [1,8,14,12,6,7,4,15,10,0,3,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step442623 : Forces 13 101 16 [1,8,14,12,6,7,4,0,10,15,3,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step427234 : Forces 13 101 15 [1,8,14,12,6,7,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step442621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442622⟩, True.intro⟩, step442623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427235 : Forces 13 101 15 [1,8,0,12,6,7,4,14,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step427236 : Forces 13 101 15 [1,8,0,12,6,7,4,0,10,14,3,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step392379 : Forces 13 101 14 [1,8,0,12,6,7,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step427233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427235⟩, True.intro⟩, step427236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326221 : Forces 13 101 13 [1,8,0,12,6,7,4,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step392379
  decide +kernel

theorem step427237 : Forces 13 101 15 [1,8,0,0,6,7,4,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step427238 : Forces 13 101 15 [1,8,14,0,6,7,4,12,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step427239 : Forces 13 101 15 [1,8,0,14,6,7,4,12,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262922c318818c2)] ?_
  decide +kernel

theorem step427240 : Forces 13 101 15 [1,8,0,0,6,7,4,12,10,14,3,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step392380 : Forces 13 101 14 [1,8,0,0,6,7,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step427237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427238⟩, step427239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326222 : Forces 13 101 13 [1,8,0,0,6,7,4,12,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step392380
  decide +kernel

theorem step326223 : Forces 13 101 13 [1,8,0,0,6,7,4,0,10,12,3,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step231745 : Forces 13 101 12 [1,8,0,0,6,7,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step326219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326220⟩, step326221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326222⟩, True.intro⟩, step326223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151714 : Forces 13 101 11 [1,8,0,0,6,7,4,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step231745
  decide +kernel

theorem step151715 : Forces 13 101 11 [1,8,0,0,6,7,4,0,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step89079 : Forces 13 101 10 [1,8,0,0,6,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151711⟩, step151712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151713⟩, step151714⟩, step151715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42895 : Forces 13 101 9 [1,8,0,0,6,7,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89079
  decide +kernel

theorem step89080 : Forces 13 101 10 [1,0,8,0,6,7,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step89081 : Forces 13 101 10 [1,9,8,0,6,7,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step89082 : Forces 13 101 10 [1,0,8,9,6,7,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 17 ?_
  decide +kernel

theorem step89083 : Forces 13 101 10 [1,0,8,0,6,7,4,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step151716 : Forces 13 101 11 [1,0,8,0,6,7,4,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151717 : Forces 13 101 11 [1,10,8,0,6,7,4,0,9,0,3,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step151718 : Forces 13 101 11 [1,0,8,10,6,7,4,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151719 : Forces 13 101 11 [1,0,8,0,6,7,4,10,9,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314818a3911c83162882),(357,p 0xc94a48b10830e1882),(1429,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step151720 : Forces 13 101 11 [1,0,8,0,6,7,4,0,9,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step89084 : Forces 13 101 10 [1,0,8,0,6,7,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step151716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151717⟩, True.intro⟩, step151718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151719⟩, True.intro⟩, step151720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89085 : Forces 13 101 10 [1,0,8,0,6,7,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step42896 : Forces 13 101 9 [1,0,8,0,6,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step89080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89081⟩, True.intro⟩, step89082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89083⟩, step89084⟩, step89085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42897 : Forces 13 101 9 [1,0,0,8,6,7,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step42898 : Forces 13 101 9 [1,0,0,0,6,7,4,8,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step89086 : Forces 13 101 10 [1,0,0,0,6,7,4,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step326224 : Forces 13 101 13 [1,9,0,0,6,7,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step427241 : Forces 13 101 15 [1,9,12,0,6,7,4,0,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step442624 : Forces 13 101 16 [1,9,12,14,6,7,4,0,8,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442625 : Forces 13 101 16 [1,9,12,14,6,7,4,15,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step442626 : Forces 13 101 16 [1,9,12,14,6,7,4,0,8,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step427242 : Forces 13 101 15 [1,9,12,14,6,7,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step442624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442625⟩, True.intro⟩, step442626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427243 : Forces 13 101 15 [1,9,12,0,6,7,4,14,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step427244 : Forces 13 101 15 [1,9,12,0,6,7,4,0,8,14,3,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step392381 : Forces 13 101 14 [1,9,12,0,6,7,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step427241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427243⟩, True.intro⟩, step427244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326225 : Forces 13 101 13 [1,9,12,0,6,7,4,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step392381
  decide +kernel

theorem step326226 : Forces 13 101 13 [1,9,0,12,6,7,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a2c418820c2),(834,p 0x3262924c941c420c2c318818c2)] ?_
  decide +kernel

theorem step326227 : Forces 13 101 13 [1,9,0,0,6,7,4,12,8,0,3,2] [] Required := by
  refine priced 40 [(2,p 0xc98a48c520628e314614a2933c718838c2),(1,p 0x19314916a40d24318818c2),(6,p 0x18c6)] ?_
  decide +kernel

theorem step326228 : Forces 13 101 13 [1,9,0,0,6,7,4,0,8,12,3,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step231746 : Forces 13 101 12 [1,9,0,0,6,7,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step326224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326225⟩, step326226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326227⟩, True.intro⟩, step326228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151721 : Forces 13 101 11 [1,9,0,0,6,7,4,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step231746
  decide +kernel

theorem step89087 : Forces 13 101 10 [1,9,0,0,6,7,4,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151721
  decide +kernel

theorem step151722 : Forces 13 101 11 [1,0,9,0,6,7,4,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151723 : Forces 13 101 11 [1,10,9,0,6,7,4,0,8,0,3,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step151724 : Forces 13 101 11 [1,0,9,10,6,7,4,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151725 : Forces 13 101 11 [1,0,9,0,6,7,4,10,8,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314818a3911c83162882),(357,p 0xc94a48b10830e1882),(1429,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step151726 : Forces 13 101 11 [1,0,9,0,6,7,4,0,8,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step89088 : Forces 13 101 10 [1,0,9,0,6,7,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step151722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151723⟩, True.intro⟩, step151724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151725⟩, True.intro⟩, step151726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89089 : Forces 13 101 10 [1,0,0,9,6,7,4,0,8,0,3,2] [] Required := by
  refine priced 10005 [(83,p 0x19314932620e2d0612828941079a3082),(909,p 0xc98a49525071283084146922082),(413,p 0x3262924c841c48e1882)] ?_
  decide +kernel

theorem step89090 : Forces 13 101 10 [1,0,0,0,6,7,4,9,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step89091 : Forces 13 101 10 [1,0,0,0,6,7,4,0,8,9,3,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step42899 : Forces 13 101 9 [1,0,0,0,6,7,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step89086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89087⟩, step89088⟩, step89089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89090⟩, True.intro⟩, step89091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42900 : Forces 13 101 9 [1,0,0,0,6,7,4,0,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step19265 : Forces 13 101 8 [1,0,0,0,6,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42895⟩, step42896⟩, step42897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42898⟩, step42899⟩, step42900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42901 : Forces 13 101 9 [1,0,0,0,6,0,4,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step151727 : Forces 13 101 11 [1,8,0,0,6,0,4,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step326229 : Forces 13 101 13 [1,8,10,0,6,0,4,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step326230 : Forces 13 101 13 [1,8,10,12,6,0,4,7,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step326231 : Forces 13 101 13 [1,8,10,0,6,12,4,7,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step326232 : Forces 13 101 13 [1,8,10,0,6,0,4,7,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step392382 : Forces 13 101 14 [1,8,10,0,6,0,4,7,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step392383 : Forces 13 101 14 [1,8,10,13,6,0,4,7,0,12,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step392384 : Forces 13 101 14 [1,8,10,0,6,13,4,7,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step427245 : Forces 13 101 15 [1,8,10,0,6,0,4,7,13,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step427246 : Forces 13 101 15 [1,8,10,14,6,0,4,7,13,12,3,2] [] Required := by
  refine collision 2 5 8 12 30 ?_
  decide +kernel

theorem step427247 : Forces 13 101 15 [1,8,10,0,6,14,4,7,13,12,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step392385 : Forces 13 101 14 [1,8,10,0,6,0,4,7,13,12,3,2] [] Required := by
  refine splitGap ?_ step427245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427246⟩, True.intro⟩, step427247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326233 : Forces 13 101 13 [1,8,10,0,6,0,4,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step392382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392383⟩, True.intro⟩, step392384⟩, True.intro⟩, True.intro⟩, step392385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231747 : Forces 13 101 12 [1,8,10,0,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step326229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326230⟩, True.intro⟩, step326231⟩, True.intro⟩, True.intro⟩, step326232⟩, step326233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151728 : Forces 13 101 11 [1,8,10,0,6,0,4,7,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step231747
  decide +kernel

theorem step326234 : Forces 13 101 13 [1,8,0,10,6,0,4,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step392386 : Forces 13 101 14 [1,8,12,10,6,0,4,7,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392387 : Forces 13 101 14 [1,8,12,10,6,13,4,7,0,0,3,2] [] Required := by
  refine collision 1 4 4 8 30 ?_
  decide +kernel

theorem step392388 : Forces 13 101 14 [1,8,12,10,6,0,4,7,13,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step392389 : Forces 13 101 14 [1,8,12,10,6,0,4,7,0,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step326235 : Forces 13 101 13 [1,8,12,10,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step392386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392387⟩, True.intro⟩, True.intro⟩, step392388⟩, step392389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326236 : Forces 13 101 13 [1,8,0,10,6,12,4,7,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step392390 : Forces 13 101 14 [1,8,0,10,6,0,4,7,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step392391 : Forces 13 101 14 [1,8,13,10,6,0,4,7,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step392392 : Forces 13 101 14 [1,8,0,10,6,13,4,7,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step392393 : Forces 13 101 14 [1,8,0,10,6,0,4,7,12,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step326237 : Forces 13 101 13 [1,8,0,10,6,0,4,7,12,0,3,2] [] Required := by
  refine splitGap ?_ step392390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392391⟩, True.intro⟩, True.intro⟩, step392392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392394 : Forces 13 101 14 [1,8,0,10,6,0,4,7,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step427248 : Forces 13 101 15 [1,8,13,10,6,0,4,7,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step427249 : Forces 13 101 15 [1,8,13,10,6,14,4,7,0,12,3,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step427250 : Forces 13 101 15 [1,8,13,10,6,0,4,7,14,12,3,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step392395 : Forces 13 101 14 [1,8,13,10,6,0,4,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step427248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427249⟩, True.intro⟩, True.intro⟩, step427250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392396 : Forces 13 101 14 [1,8,0,10,6,13,4,7,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step392397 : Forces 13 101 14 [1,8,0,10,6,0,4,7,13,12,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step326238 : Forces 13 101 13 [1,8,0,10,6,0,4,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step392394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392395⟩, True.intro⟩, True.intro⟩, step392396⟩, True.intro⟩, True.intro⟩, step392397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231748 : Forces 13 101 12 [1,8,0,10,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step326234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326235⟩, True.intro⟩, True.intro⟩, step326236⟩, True.intro⟩, True.intro⟩, step326237⟩, step326238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151729 : Forces 13 101 11 [1,8,0,10,6,0,4,7,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step231748
  decide +kernel

theorem step151730 : Forces 13 101 11 [1,8,0,0,6,10,4,7,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1964c4a0624e25261292913c518828c2),(476,p 0x653252812938d24318818c2),(953,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step151731 : Forces 13 101 11 [1,8,0,0,6,0,4,7,10,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step326239 : Forces 13 101 13 [1,8,0,0,6,0,4,7,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step427251 : Forces 13 101 15 [1,8,12,0,6,0,4,7,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step427252 : Forces 13 101 15 [1,8,12,14,6,0,4,7,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step427253 : Forces 13 101 15 [1,8,12,0,6,14,4,7,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step427254 : Forces 13 101 15 [1,8,12,0,6,0,4,7,14,10,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step392398 : Forces 13 101 14 [1,8,12,0,6,0,4,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step427251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427252⟩, True.intro⟩, step427253⟩, True.intro⟩, True.intro⟩, step427254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326240 : Forces 13 101 13 [1,8,12,0,6,0,4,7,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step392398
  decide +kernel

theorem step427255 : Forces 13 101 15 [1,8,0,12,6,0,4,7,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448734 : Forces 13 101 17 [1,8,14,12,6,0,4,7,0,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448735 : Forces 13 101 17 [1,8,14,12,6,16,4,7,0,10,3,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step448736 : Forces 13 101 17 [1,8,14,12,6,0,4,7,16,10,3,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step442627 : Forces 13 101 16 [1,8,14,12,6,0,4,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step448734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448735⟩, True.intro⟩, True.intro⟩, step448736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427256 : Forces 13 101 15 [1,8,14,12,6,0,4,7,0,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442627
  decide +kernel

theorem step427257 : Forces 13 101 15 [1,8,0,12,6,14,4,7,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step427258 : Forces 13 101 15 [1,8,0,12,6,0,4,7,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step392399 : Forces 13 101 14 [1,8,0,12,6,0,4,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step427255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427256⟩, True.intro⟩, True.intro⟩, step427257⟩, True.intro⟩, True.intro⟩, step427258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326241 : Forces 13 101 13 [1,8,0,12,6,0,4,7,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step392399
  decide +kernel

theorem step326242 : Forces 13 101 13 [1,8,0,0,6,12,4,7,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step326243 : Forces 13 101 13 [1,8,0,0,6,0,4,7,12,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step231749 : Forces 13 101 12 [1,8,0,0,6,0,4,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step326239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326240⟩, step326241⟩, True.intro⟩, step326242⟩, True.intro⟩, True.intro⟩, step326243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151732 : Forces 13 101 11 [1,8,0,0,6,0,4,7,0,10,3,2] [] Required := by
  refine advance 6 8 ?_ step231749
  decide +kernel

theorem step89092 : Forces 13 101 10 [1,8,0,0,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step151727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151728⟩, step151729⟩, True.intro⟩, step151730⟩, True.intro⟩, True.intro⟩, step151731⟩, step151732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42902 : Forces 13 101 9 [1,8,0,0,6,0,4,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89092
  decide +kernel

theorem step89093 : Forces 13 101 10 [1,0,8,0,6,0,4,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step326244 : Forces 13 101 13 [1,9,8,0,6,0,4,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step326245 : Forces 13 101 13 [1,9,8,12,6,0,4,7,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step326246 : Forces 13 101 13 [1,9,8,0,6,12,4,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step392400 : Forces 13 101 14 [1,9,8,0,6,0,4,7,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step392401 : Forces 13 101 14 [1,9,8,13,6,0,4,7,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step392402 : Forces 13 101 14 [1,9,8,0,6,13,4,7,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step392403 : Forces 13 101 14 [1,9,8,0,6,0,4,7,12,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step326247 : Forces 13 101 13 [1,9,8,0,6,0,4,7,12,0,3,2] [] Required := by
  refine splitGap ?_ step392400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392401⟩, True.intro⟩, step392402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326248 : Forces 13 101 13 [1,9,8,0,6,0,4,7,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231750 : Forces 13 101 12 [1,9,8,0,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step326244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326245⟩, True.intro⟩, step326246⟩, True.intro⟩, True.intro⟩, step326247⟩, step326248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151733 : Forces 13 101 11 [1,9,8,0,6,0,4,7,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step231750
  decide +kernel

theorem step89094 : Forces 13 101 10 [1,9,8,0,6,0,4,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151733
  decide +kernel

theorem step151734 : Forces 13 101 11 [1,0,8,9,6,0,4,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step151735 : Forces 13 101 11 [1,10,8,9,6,0,4,7,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step151736 : Forces 13 101 11 [1,0,8,9,6,10,4,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step151737 : Forces 13 101 11 [1,0,8,9,6,0,4,7,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step151738 : Forces 13 101 11 [1,0,8,9,6,0,4,7,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step89095 : Forces 13 101 10 [1,0,8,9,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step151734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151736⟩, True.intro⟩, True.intro⟩, step151737⟩, step151738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89096 : Forces 13 101 10 [1,0,8,0,6,9,4,7,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step89097 : Forces 13 101 10 [1,0,8,0,6,0,4,7,9,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step151739 : Forces 13 101 11 [1,0,8,0,6,0,4,7,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step151740 : Forces 13 101 11 [1,10,8,0,6,0,4,7,0,9,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step151741 : Forces 13 101 11 [1,0,8,10,6,0,4,7,0,9,3,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c8314418820c3162882),(1923,p 0xa1082)] ?_
  decide +kernel

theorem step151742 : Forces 13 101 11 [1,0,8,0,6,10,4,7,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step151743 : Forces 13 101 11 [1,0,8,0,6,0,4,7,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step89098 : Forces 13 101 10 [1,0,8,0,6,0,4,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step151739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151740⟩, True.intro⟩, step151741⟩, True.intro⟩, step151742⟩, True.intro⟩, True.intro⟩, step151743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42903 : Forces 13 101 9 [1,0,8,0,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step89093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89094⟩, True.intro⟩, step89095⟩, True.intro⟩, step89096⟩, True.intro⟩, True.intro⟩, step89097⟩, step89098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89099 : Forces 13 101 10 [1,0,0,8,6,0,4,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step326249 : Forces 13 101 13 [1,9,0,8,6,0,4,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step392404 : Forces 13 101 14 [1,9,12,8,6,0,4,7,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392405 : Forces 13 101 14 [1,9,12,8,6,13,4,7,0,0,3,2] [] Required := by
  refine collision 0 4 4 8 30 ?_
  decide +kernel

theorem step392406 : Forces 13 101 14 [1,9,12,8,6,0,4,7,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step442628 : Forces 13 101 16 [1,9,12,8,6,0,4,7,0,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step442629 : Forces 13 101 16 [1,9,12,8,6,15,4,7,0,13,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step442630 : Forces 13 101 16 [1,9,12,8,6,0,4,7,15,13,3,2] [] Required := by
  refine collision 1 5 7 10 35 ?_
  decide +kernel

theorem step427259 : Forces 13 101 15 [1,9,12,8,6,0,4,7,0,13,3,2] [] Required := by
  refine splitGap ?_ step442628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442629⟩, True.intro⟩, True.intro⟩, step442630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392407 : Forces 13 101 14 [1,9,12,8,6,0,4,7,0,13,3,2] [] Required := by
  refine advance 3 5 ?_ step427259
  decide +kernel

theorem step326250 : Forces 13 101 13 [1,9,12,8,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step392404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392405⟩, True.intro⟩, True.intro⟩, step392406⟩, step392407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392408 : Forces 13 101 14 [1,9,0,8,6,12,4,7,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392409 : Forces 13 101 14 [1,9,13,8,6,12,4,7,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step392410 : Forces 13 101 14 [1,9,0,8,6,12,4,7,13,0,3,2] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step392411 : Forces 13 101 14 [1,9,0,8,6,12,4,7,0,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step326251 : Forces 13 101 13 [1,9,0,8,6,12,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step392408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392410⟩, step392411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326252 : Forces 13 101 13 [1,9,0,8,6,0,4,7,12,0,3,2] [] Required := by
  refine priced 9999 [(286,p 0xc98a48c520628e4c931441883c518828c2),(285,p 0xc98a48c520628e4c931441882c518828c2),(286,p 0xc98a48c5205a8e4c931441882c518828c2)] ?_
  decide +kernel

theorem step392412 : Forces 13 101 14 [1,9,0,8,6,0,4,7,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448737 : Forces 13 101 17 [1,9,13,8,6,0,4,7,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448738 : Forces 13 101 17 [1,9,13,8,6,16,4,7,0,12,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step448739 : Forces 13 101 17 [1,9,13,8,6,0,4,7,16,12,3,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step442631 : Forces 13 101 16 [1,9,13,8,6,0,4,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step448737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448738⟩, True.intro⟩, True.intro⟩, step448739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427260 : Forces 13 101 15 [1,9,13,8,6,0,4,7,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442631
  decide +kernel

theorem step392413 : Forces 13 101 14 [1,9,13,8,6,0,4,7,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step427260
  decide +kernel

theorem step392414 : Forces 13 101 14 [1,9,0,8,6,13,4,7,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step392415 : Forces 13 101 14 [1,9,0,8,6,0,4,7,13,12,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step326253 : Forces 13 101 13 [1,9,0,8,6,0,4,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step392412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392413⟩, True.intro⟩, True.intro⟩, step392414⟩, True.intro⟩, True.intro⟩, step392415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231751 : Forces 13 101 12 [1,9,0,8,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step326249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326250⟩, True.intro⟩, True.intro⟩, step326251⟩, True.intro⟩, True.intro⟩, step326252⟩, step326253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151744 : Forces 13 101 11 [1,9,0,8,6,0,4,7,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step231751
  decide +kernel

theorem step89100 : Forces 13 101 10 [1,9,0,8,6,0,4,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151744
  decide +kernel

theorem step151745 : Forces 13 101 11 [1,0,9,8,6,0,4,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step151746 : Forces 13 101 11 [1,10,9,8,6,0,4,7,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step151747 : Forces 13 101 11 [1,0,9,8,6,10,4,7,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step151748 : Forces 13 101 11 [1,0,9,8,6,0,4,7,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step151749 : Forces 13 101 11 [1,0,9,8,6,0,4,7,0,10,3,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c8314418820c3162882),(1923,p 0xa1082)] ?_
  decide +kernel

theorem step89101 : Forces 13 101 10 [1,0,9,8,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step151745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151747⟩, True.intro⟩, True.intro⟩, step151748⟩, step151749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89102 : Forces 13 101 10 [1,0,0,8,6,9,4,7,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step89103 : Forces 13 101 10 [1,0,0,8,6,0,4,7,9,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step89104 : Forces 13 101 10 [1,0,0,8,6,0,4,7,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step42904 : Forces 13 101 9 [1,0,0,8,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step89099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89100⟩, step89101⟩, True.intro⟩, True.intro⟩, step89102⟩, True.intro⟩, True.intro⟩, step89103⟩, step89104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42905 : Forces 13 101 9 [1,0,0,0,6,8,4,7,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step42906 : Forces 13 101 9 [1,0,0,0,6,0,4,7,8,0,3,2] [] Required := by
  refine priced 9997 [(625,p 0x326292314818a39324c5227962882),(208,p 0x326292314818a39324c51a5962882),(1250,p 0x38a1082)] ?_
  decide +kernel

theorem step42907 : Forces 13 101 9 [1,0,0,0,6,0,4,7,0,8,3,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step19266 : Forces 13 101 8 [1,0,0,0,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42902⟩, step42903⟩, step42904⟩, True.intro⟩, step42905⟩, True.intro⟩, True.intro⟩, step42906⟩, step42907⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
