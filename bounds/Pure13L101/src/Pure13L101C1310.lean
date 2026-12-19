import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38288 : Forces 13 101 9 [1,0,0,0,4,0,3,0,6,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step140882 : Forces 13 101 11 [1,8,0,0,4,0,3,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step218515 : Forces 13 101 12 [1,8,10,0,4,0,3,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step311625 : Forces 13 101 13 [1,8,10,11,4,0,3,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311626 : Forces 13 101 13 [1,8,10,11,4,12,3,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step311627 : Forces 13 101 13 [1,8,10,11,4,0,3,12,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step311628 : Forces 13 101 13 [1,8,10,11,4,0,3,0,6,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step218516 : Forces 13 101 12 [1,8,10,11,4,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step311625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311626⟩, True.intro⟩, step311627⟩, True.intro⟩, step311628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218517 : Forces 13 101 12 [1,8,10,0,4,11,3,0,6,0,5,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step218518 : Forces 13 101 12 [1,8,10,0,4,0,3,11,6,0,5,2] [] Required := by
  refine priced 5003 [(59,p 0xc98a48c520628e54931488e41852082902),(235,p 0xc98a48c520628e4c931488e41852082902),(59,p 0xc98a48c520628e4c931478a41852082902),(59,p 0xc98a48c520628e4c831478a41852082902)] ?_
  decide +kernel

theorem step218519 : Forces 13 101 12 [1,8,10,0,4,0,3,0,6,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step140883 : Forces 13 101 11 [1,8,10,0,4,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step218515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218516⟩, True.intro⟩, step218517⟩, True.intro⟩, step218518⟩, True.intro⟩, step218519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218520 : Forces 13 101 12 [1,8,0,10,4,0,3,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311629 : Forces 13 101 13 [1,8,11,10,4,0,3,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311630 : Forces 13 101 13 [1,8,11,10,4,12,3,0,6,0,5,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step311631 : Forces 13 101 13 [1,8,11,10,4,0,3,12,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step311632 : Forces 13 101 13 [1,8,11,10,4,0,3,0,6,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step218521 : Forces 13 101 12 [1,8,11,10,4,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step311629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311630⟩, True.intro⟩, step311631⟩, True.intro⟩, step311632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218522 : Forces 13 101 12 [1,8,0,10,4,11,3,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step218523 : Forces 13 101 12 [1,8,0,10,4,0,3,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step311633 : Forces 13 101 13 [1,8,0,10,4,0,3,0,6,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311634 : Forces 13 101 13 [1,8,12,10,4,0,3,0,6,11,5,2] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step311635 : Forces 13 101 13 [1,8,0,10,4,12,3,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step311636 : Forces 13 101 13 [1,8,0,10,4,0,3,12,6,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step218524 : Forces 13 101 12 [1,8,0,10,4,0,3,0,6,11,5,2] [] Required := by
  refine splitGap ?_ step311633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311634⟩, True.intro⟩, True.intro⟩, step311635⟩, True.intro⟩, step311636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140884 : Forces 13 101 11 [1,8,0,10,4,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step218520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218521⟩, True.intro⟩, True.intro⟩, step218522⟩, True.intro⟩, step218523⟩, True.intro⟩, step218524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218525 : Forces 13 101 12 [1,8,0,0,4,10,3,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step311637 : Forces 13 101 13 [1,8,11,0,4,10,3,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step311638 : Forces 13 101 13 [1,8,11,12,4,10,3,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step311639 : Forces 13 101 13 [1,8,11,0,4,10,3,12,6,0,5,2] [] Required := by
  refine priced 10005 [(536,p 0x64c5246290314718a30a51498e41872083902),(357,p 0x64a5242108)] ?_
  decide +kernel

theorem step311640 : Forces 13 101 13 [1,8,11,0,4,10,3,0,6,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step218526 : Forces 13 101 12 [1,8,11,0,4,10,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step311637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311639⟩, True.intro⟩, step311640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218527 : Forces 13 101 12 [1,8,0,11,4,10,3,0,6,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step218528 : Forces 13 101 12 [1,8,0,0,4,10,3,11,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step218529 : Forces 13 101 12 [1,8,0,0,4,10,3,0,6,11,5,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step140885 : Forces 13 101 11 [1,8,0,0,4,10,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step218525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218526⟩, step218527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218528⟩, True.intro⟩, step218529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140886 : Forces 13 101 11 [1,8,0,0,4,0,3,10,6,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c99262913c518828c2),(1,p 0x19314918a40c51c992628f2c518828c2),(1,p 0x19314916a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step140887 : Forces 13 101 11 [1,8,0,0,4,0,3,0,6,10,5,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step80243 : Forces 13 101 10 [1,8,0,0,4,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step140882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140883⟩, step140884⟩, True.intro⟩, step140885⟩, True.intro⟩, step140886⟩, True.intro⟩, step140887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38289 : Forces 13 101 9 [1,8,0,0,4,0,3,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step80243
  decide +kernel

theorem step80244 : Forces 13 101 10 [1,0,8,0,4,0,3,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step218530 : Forces 13 101 12 [1,9,8,0,4,0,3,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218531 : Forces 13 101 12 [1,9,8,11,4,0,3,0,6,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x32629264c41c99262873103986),(833,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step218532 : Forces 13 101 12 [1,9,8,0,4,11,3,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step218533 : Forces 13 101 12 [1,9,8,0,4,0,3,11,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step218534 : Forces 13 101 12 [1,9,8,0,4,0,3,0,6,11,5,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step140888 : Forces 13 101 11 [1,9,8,0,4,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step218530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218531⟩, True.intro⟩, step218532⟩, True.intro⟩, step218533⟩, True.intro⟩, step218534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80245 : Forces 13 101 10 [1,9,8,0,4,0,3,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step140888
  decide +kernel

theorem step80246 : Forces 13 101 10 [1,0,8,9,4,0,3,0,6,0,5,2] [] Required := by
  refine priced 10003 [(227,p 0x19314932620e4c931439881cc3162882),(228,p 0x19314932620e4c831439881cc3162882),(227,p 0x193149264a0e4c831439881cc3162882),(341,p 0x64c524992838f1cc5162882),(227,p 0x64b524992838f1cc5162882)] ?_
  decide +kernel

theorem step140889 : Forces 13 101 11 [1,0,8,0,4,9,3,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step421477 : Forces 13 101 15 [1,10,8,0,4,9,3,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step421478 : Forces 13 101 15 [1,10,8,14,4,9,3,0,6,0,5,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step421479 : Forces 13 101 15 [1,10,8,0,4,9,3,14,6,0,5,2] [] Required := by
  refine priced 10005 [(286,p 0x19314918a40b51c88e41862083102),(1143,p 0x1931491a2906)] ?_
  decide +kernel

theorem step421480 : Forces 13 101 15 [1,10,8,0,4,9,3,0,6,14,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step382850 : Forces 13 101 14 [1,10,8,0,4,9,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step421477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421479⟩, True.intro⟩, step421480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311641 : Forces 13 101 13 [1,10,8,0,4,9,3,0,6,0,5,2] [] Required := by
  refine advance 4 6 ?_ step382850
  decide +kernel

theorem step218535 : Forces 13 101 12 [1,10,8,0,4,9,3,0,6,0,5,2] [] Required := by
  refine advance 5 7 ?_ step311641
  decide +kernel

theorem step140890 : Forces 13 101 11 [1,10,8,0,4,9,3,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step218535
  decide +kernel

theorem step140891 : Forces 13 101 11 [1,0,8,10,4,9,3,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step140892 : Forces 13 101 11 [1,0,8,0,4,9,3,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 16 ?_
  decide +kernel

theorem step140893 : Forces 13 101 11 [1,0,8,0,4,9,3,0,6,10,5,2] [] Required := by
  refine collision 4 7 8 10 16 ?_
  decide +kernel

theorem step80247 : Forces 13 101 10 [1,0,8,0,4,9,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step140889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140890⟩, True.intro⟩, step140891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140892⟩, True.intro⟩, step140893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80248 : Forces 13 101 10 [1,0,8,0,4,0,3,9,6,0,5,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step80249 : Forces 13 101 10 [1,0,8,0,4,0,3,0,6,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38290 : Forces 13 101 9 [1,0,8,0,4,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step80244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80245⟩, True.intro⟩, step80246⟩, True.intro⟩, step80247⟩, True.intro⟩, step80248⟩, True.intro⟩, step80249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80250 : Forces 13 101 10 [1,0,0,8,4,0,3,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step218536 : Forces 13 101 12 [1,9,0,8,4,0,3,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218537 : Forces 13 101 12 [1,9,11,8,4,0,3,0,6,0,5,2] [] Required := by
  refine priced 10004 [(313,p 0x32629264c41c99262883103986),(312,p 0x1931492a520e4473143988),(625,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step218538 : Forces 13 101 12 [1,9,0,8,4,11,3,0,6,0,5,2] [] Required := by
  refine priced 5001 [(238,p 0xc98a49931071483094144a083c718838c2),(159,p 0x64c5249928388418420a2c518828c2),(952,p 0x5294)] ?_
  decide +kernel

theorem step218539 : Forces 13 101 12 [1,9,0,8,4,0,3,11,6,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step218540 : Forces 13 101 12 [1,9,0,8,4,0,3,0,6,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x32620e4c8314398834518828c2),(3,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step140894 : Forces 13 101 11 [1,9,0,8,4,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step218536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218537⟩, True.intro⟩, True.intro⟩, step218538⟩, True.intro⟩, step218539⟩, True.intro⟩, step218540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80251 : Forces 13 101 10 [1,9,0,8,4,0,3,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step140894
  decide +kernel

theorem step80252 : Forces 13 101 10 [1,0,9,8,4,0,3,0,6,0,5,2] [] Required := by
  refine priced 10003 [(227,p 0x19314932620e4c931439881cc3162882),(228,p 0x19314932620e4c831439881cc3162882),(227,p 0x193149264a0e4c831439881cc3162882),(341,p 0x64c524992838f1cc5162882),(227,p 0x64b524992838f1cc5162882)] ?_
  decide +kernel

theorem step80253 : Forces 13 101 10 [1,0,0,8,4,9,3,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step80254 : Forces 13 101 10 [1,0,0,8,4,0,3,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step80255 : Forces 13 101 10 [1,0,0,8,4,0,3,0,6,9,5,2] [] Required := by
  refine priced 10002 [(204,p 0x64c41c99262883107962882),(408,p 0x64b41c78e62873105962882),(817,p 0x4c941c78e628731058e1882)] ?_
  decide +kernel

theorem step38291 : Forces 13 101 9 [1,0,0,8,4,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step80250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80251⟩, step80252⟩, True.intro⟩, True.intro⟩, step80253⟩, True.intro⟩, step80254⟩, True.intro⟩, step80255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38292 : Forces 13 101 9 [1,0,0,0,4,8,3,0,6,0,5,2] [] Required := by
  refine priced 9998 [(238,p 0x32629264c41c620c31052679e3882),(952,p 0x193149264a0e21061e58e1882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step38293 : Forces 13 101 9 [1,0,0,0,4,0,3,8,6,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0x326292314818a39930c52689e3882),(686,p 0x326292314818a39324c51e6962882),(1569,p 0x38a1082)] ?_
  decide +kernel

theorem step38294 : Forces 13 101 9 [1,0,0,0,4,0,3,0,6,8,5,2] [] Required := by
  refine priced 10004 [(313,p 0xc98839120c51e5962882),(625,p 0x992838f1cc51e58e1882),(312,p 0x992838f1cc51658e1882),(625,p 0x992838f1cc51648e1882)] ?_
  decide +kernel

theorem step17191 : Forces 13 101 8 [1,0,0,0,4,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38289⟩, step38290⟩, step38291⟩, True.intro⟩, step38292⟩, True.intro⟩, step38293⟩, True.intro⟩, step38294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7946 : Forces 13 101 7 [1,0,0,0,4,0,3,0,6,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17191
  decide +kernel

theorem step38295 : Forces 13 101 9 [1,0,0,0,4,0,3,0,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step140895 : Forces 13 101 11 [1,8,0,0,4,0,3,0,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step311642 : Forces 13 101 13 [1,8,10,0,4,0,3,0,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step421481 : Forces 13 101 15 [1,8,10,12,4,0,3,0,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step421482 : Forces 13 101 15 [1,8,10,12,4,14,3,0,0,6,5,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step439906 : Forces 13 101 16 [1,8,10,12,4,0,3,14,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step439907 : Forces 13 101 16 [1,8,10,12,4,15,3,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step439908 : Forces 13 101 16 [1,8,10,12,4,0,3,14,15,6,5,2] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step421483 : Forces 13 101 15 [1,8,10,12,4,0,3,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step439906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439907⟩, True.intro⟩, True.intro⟩, step439908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421484 : Forces 13 101 15 [1,8,10,12,4,0,3,0,14,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x1121071e398a)] ?_
  decide +kernel

theorem step382851 : Forces 13 101 14 [1,8,10,12,4,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step421481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421482⟩, True.intro⟩, step421483⟩, step421484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311643 : Forces 13 101 13 [1,8,10,12,4,0,3,0,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step382851
  decide +kernel

theorem step311644 : Forces 13 101 13 [1,8,10,0,4,12,3,0,0,6,5,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step421485 : Forces 13 101 15 [1,8,10,0,4,0,3,12,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421486 : Forces 13 101 15 [1,8,10,14,4,0,3,12,0,6,5,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step421487 : Forces 13 101 15 [1,8,10,0,4,14,3,12,0,6,5,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step447453 : Forces 13 101 17 [1,8,10,0,4,0,3,12,14,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447454 : Forces 13 101 17 [1,8,10,16,4,0,3,12,14,6,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step447455 : Forces 13 101 17 [1,8,10,0,4,16,3,12,14,6,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step439909 : Forces 13 101 16 [1,8,10,0,4,0,3,12,14,6,5,2] [] Required := by
  refine splitGap ?_ step447453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447454⟩, True.intro⟩, step447455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421488 : Forces 13 101 15 [1,8,10,0,4,0,3,12,14,6,5,2] [] Required := by
  refine advance 6 8 ?_ step439909
  decide +kernel

theorem step382852 : Forces 13 101 14 [1,8,10,0,4,0,3,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step421485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421486⟩, True.intro⟩, step421487⟩, True.intro⟩, True.intro⟩, step421488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311645 : Forces 13 101 13 [1,8,10,0,4,0,3,12,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step382852
  decide +kernel

theorem step311646 : Forces 13 101 13 [1,8,10,0,4,0,3,0,12,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step218541 : Forces 13 101 12 [1,8,10,0,4,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step311642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311643⟩, True.intro⟩, step311644⟩, True.intro⟩, step311645⟩, step311646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140896 : Forces 13 101 11 [1,8,10,0,4,0,3,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step218541
  decide +kernel

theorem step311647 : Forces 13 101 13 [1,8,0,10,4,0,3,0,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step439910 : Forces 13 101 16 [1,8,12,10,4,0,3,0,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step439911 : Forces 13 101 16 [1,8,12,10,4,15,3,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step447456 : Forces 13 101 17 [1,8,12,10,4,0,3,15,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447457 : Forces 13 101 17 [1,8,12,10,4,16,3,15,0,6,5,2] [] Required := by
  refine collision 1 5 5 8 34 ?_
  decide +kernel

theorem step447458 : Forces 13 101 17 [1,8,12,10,4,0,3,15,16,6,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step439912 : Forces 13 101 16 [1,8,12,10,4,0,3,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step447456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447457⟩, True.intro⟩, True.intro⟩, step447458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439913 : Forces 13 101 16 [1,8,12,10,4,0,3,0,15,6,5,2] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step421489 : Forces 13 101 15 [1,8,12,10,4,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step439910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439911⟩, True.intro⟩, step439912⟩, step439913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382853 : Forces 13 101 14 [1,8,12,10,4,0,3,0,0,6,5,2] [] Required := by
  refine advance 3 5 ?_ step421489
  decide +kernel

theorem step311648 : Forces 13 101 13 [1,8,12,10,4,0,3,0,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step382853
  decide +kernel

theorem step311649 : Forces 13 101 13 [1,8,0,10,4,12,3,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x194c841c420c2c418820c2),(3,p 0x1344841c18c6)] ?_
  decide +kernel

theorem step311650 : Forces 13 101 13 [1,8,0,10,4,0,3,12,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x12948731818c6),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step439914 : Forces 13 101 16 [1,8,0,10,4,0,3,0,12,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step439915 : Forces 13 101 16 [1,8,15,10,4,0,3,0,12,6,5,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step439916 : Forces 13 101 16 [1,8,0,10,4,15,3,0,12,6,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step439917 : Forces 13 101 16 [1,8,0,10,4,0,3,15,12,6,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step421490 : Forces 13 101 15 [1,8,0,10,4,0,3,0,12,6,5,2] [] Required := by
  refine splitGap ?_ step439914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439915⟩, True.intro⟩, True.intro⟩, step439916⟩, True.intro⟩, step439917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382854 : Forces 13 101 14 [1,8,0,10,4,0,3,0,12,6,5,2] [] Required := by
  refine advance 3 5 ?_ step421490
  decide +kernel

theorem step311651 : Forces 13 101 13 [1,8,0,10,4,0,3,0,12,6,5,2] [] Required := by
  refine advance 9 12 ?_ step382854
  decide +kernel

theorem step218542 : Forces 13 101 12 [1,8,0,10,4,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step311647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311648⟩, True.intro⟩, True.intro⟩, step311649⟩, True.intro⟩, step311650⟩, step311651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140897 : Forces 13 101 11 [1,8,0,10,4,0,3,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step218542
  decide +kernel

theorem step140898 : Forces 13 101 11 [1,8,0,0,4,10,3,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step140899 : Forces 13 101 11 [1,8,0,0,4,0,3,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step140900 : Forces 13 101 11 [1,8,0,0,4,0,3,0,10,6,5,2] [] Required := by
  refine priced 10000 [(441,p 0x64c41c890628f2c518828c2),(1471,p 0x4c841c78e628b24318818c2),(147,p 0x890838f1cc51618c6),(882,p 0x2108)] ?_
  decide +kernel

theorem step80256 : Forces 13 101 10 [1,8,0,0,4,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140896⟩, step140897⟩, True.intro⟩, step140898⟩, True.intro⟩, step140899⟩, step140900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38296 : Forces 13 101 9 [1,8,0,0,4,0,3,0,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step80256
  decide +kernel

theorem step80257 : Forces 13 101 10 [1,0,8,0,4,0,3,0,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step311652 : Forces 13 101 13 [1,9,8,0,4,0,3,0,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step311653 : Forces 13 101 13 [1,9,8,12,4,0,3,0,0,6,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x55121071e398a),(3333,p 0x1544841c318c)] ?_
  decide +kernel

theorem step311654 : Forces 13 101 13 [1,9,8,0,4,12,3,0,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x6532107162906),(1,p 0x134c841c2908),(1,p 0x1344841c2908)] ?_
  decide +kernel

theorem step421491 : Forces 13 101 15 [1,9,8,0,4,0,3,12,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421492 : Forces 13 101 15 [1,9,8,14,4,0,3,12,0,6,5,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step421493 : Forces 13 101 15 [1,9,8,0,4,14,3,12,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step421494 : Forces 13 101 15 [1,9,8,0,4,0,3,12,14,6,5,2] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162906)] ?_
  decide +kernel

theorem step382855 : Forces 13 101 14 [1,9,8,0,4,0,3,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step421491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421492⟩, True.intro⟩, step421493⟩, True.intro⟩, True.intro⟩, step421494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311655 : Forces 13 101 13 [1,9,8,0,4,0,3,12,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step382855
  decide +kernel

theorem step311656 : Forces 13 101 13 [1,9,8,0,4,0,3,0,12,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step218543 : Forces 13 101 12 [1,9,8,0,4,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step311652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311653⟩, True.intro⟩, step311654⟩, True.intro⟩, step311655⟩, step311656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140901 : Forces 13 101 11 [1,9,8,0,4,0,3,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step218543
  decide +kernel

theorem step80258 : Forces 13 101 10 [1,9,8,0,4,0,3,0,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step140901
  decide +kernel

theorem step80259 : Forces 13 101 10 [1,0,8,9,4,0,3,0,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step80260 : Forces 13 101 10 [1,0,8,0,4,9,3,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step140902 : Forces 13 101 11 [1,0,8,0,4,0,3,9,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step140903 : Forces 13 101 11 [1,10,8,0,4,0,3,9,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step140904 : Forces 13 101 11 [1,0,8,10,4,0,3,9,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e44831439881cc3162882),(2,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step140905 : Forces 13 101 11 [1,0,8,0,4,10,3,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step140906 : Forces 13 101 11 [1,0,8,0,4,0,3,9,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step80261 : Forces 13 101 10 [1,0,8,0,4,0,3,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step140902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140903⟩, True.intro⟩, step140904⟩, True.intro⟩, step140905⟩, True.intro⟩, True.intro⟩, step140906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80262 : Forces 13 101 10 [1,0,8,0,4,0,3,0,9,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38297 : Forces 13 101 9 [1,0,8,0,4,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step80257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80258⟩, True.intro⟩, step80259⟩, True.intro⟩, step80260⟩, True.intro⟩, step80261⟩, step80262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80263 : Forces 13 101 10 [1,0,0,8,4,0,3,0,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c99062873105962882),(1,p 0x194c941c88e62863104922082),(1,p 0x9a6420e3c631438e1882)] ?_
  decide +kernel

theorem step421495 : Forces 13 101 15 [1,9,0,8,4,0,3,0,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step439918 : Forces 13 101 16 [1,9,14,8,4,0,3,0,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step439919 : Forces 13 101 16 [1,9,14,8,4,15,3,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step447459 : Forces 13 101 17 [1,9,14,8,4,0,3,15,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447460 : Forces 13 101 17 [1,9,14,8,4,16,3,15,0,6,5,2] [] Required := by
  refine collision 1 3 4 7 23 ?_
  decide +kernel

theorem step447461 : Forces 13 101 17 [1,9,14,8,4,0,3,15,16,6,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step439920 : Forces 13 101 16 [1,9,14,8,4,0,3,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step447459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447460⟩, True.intro⟩, True.intro⟩, step447461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439921 : Forces 13 101 16 [1,9,14,8,4,0,3,0,15,6,5,2] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step421496 : Forces 13 101 15 [1,9,14,8,4,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step439918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439919⟩, True.intro⟩, step439920⟩, step439921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421497 : Forces 13 101 15 [1,9,0,8,4,14,3,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x194c941c420c2c418820c2),(2,p 0x1344841c18c6)] ?_
  decide +kernel

theorem step421498 : Forces 13 101 15 [1,9,0,8,4,0,3,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step439922 : Forces 13 101 16 [1,9,0,8,4,0,3,0,14,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step439923 : Forces 13 101 16 [1,9,15,8,4,0,3,0,14,6,5,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step439924 : Forces 13 101 16 [1,9,0,8,4,15,3,0,14,6,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step447462 : Forces 13 101 17 [1,9,0,8,4,0,3,15,14,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step447463 : Forces 13 101 17 [1,9,16,8,4,0,3,15,14,6,5,2] [] Required := by
  refine collision 1 3 8 11 25 ?_
  decide +kernel

theorem step447464 : Forces 13 101 17 [1,9,0,8,4,16,3,15,14,6,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step439925 : Forces 13 101 16 [1,9,0,8,4,0,3,15,14,6,5,2] [] Required := by
  refine splitGap ?_ step447462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447463⟩, True.intro⟩, True.intro⟩, step447464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421499 : Forces 13 101 15 [1,9,0,8,4,0,3,0,14,6,5,2] [] Required := by
  refine splitGap ?_ step439922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439923⟩, True.intro⟩, True.intro⟩, step439924⟩, True.intro⟩, step439925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382856 : Forces 13 101 14 [1,9,0,8,4,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step421495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421496⟩, True.intro⟩, True.intro⟩, step421497⟩, True.intro⟩, step421498⟩, step421499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311657 : Forces 13 101 13 [1,9,0,8,4,0,3,0,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step382856
  decide +kernel

theorem step218544 : Forces 13 101 12 [1,9,0,8,4,0,3,0,0,6,5,2] [] Required := by
  refine advance 3 5 ?_ step311657
  decide +kernel

theorem step140907 : Forces 13 101 11 [1,9,0,8,4,0,3,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step218544
  decide +kernel

theorem step80264 : Forces 13 101 10 [1,9,0,8,4,0,3,0,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step140907
  decide +kernel

theorem step80265 : Forces 13 101 10 [1,0,9,8,4,0,3,0,0,6,5,2] [] Required := by
  refine priced 10000 [(185,p 0xcb2620e44831441881cc3162882),(278,p 0xcb2620e448314398818c3162882),(185,p 0xcaa520e448314398818c3162882),(185,p 0x655250722398a1cc4162882),(834,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step80266 : Forces 13 101 10 [1,0,0,8,4,9,3,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step80267 : Forces 13 101 10 [1,0,0,8,4,0,3,9,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step80268 : Forces 13 101 10 [1,0,0,8,4,0,3,0,9,6,5,2] [] Required := by
  refine priced 10002 [(204,p 0x64c41c99262883107962882),(408,p 0x64b41c78e62873105962882),(817,p 0x4c941c78e628731058e1882)] ?_
  decide +kernel

theorem step38298 : Forces 13 101 9 [1,0,0,8,4,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step80263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80264⟩, step80265⟩, True.intro⟩, True.intro⟩, step80266⟩, True.intro⟩, step80267⟩, step80268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38299 : Forces 13 101 9 [1,0,0,0,4,8,3,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step38300 : Forces 13 101 9 [1,0,0,0,4,0,3,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step38301 : Forces 13 101 9 [1,0,0,0,4,0,3,0,8,6,5,2] [] Required := by
  refine priced 10004 [(313,p 0xc98839120c51e5962882),(625,p 0x992838f1cc51e58e1882),(312,p 0x992838f1cc51658e1882),(625,p 0x992838f1cc51648e1882)] ?_
  decide +kernel

theorem step17192 : Forces 13 101 8 [1,0,0,0,4,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step38295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38296⟩, step38297⟩, step38298⟩, True.intro⟩, step38299⟩, True.intro⟩, step38300⟩, step38301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7947 : Forces 13 101 7 [1,0,0,0,4,0,3,0,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step17192
  decide +kernel

theorem step3080 : Forces 13 101 6 [1,0,0,0,0,4,3,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c92838941889e5962882),(1,p 0x32cb2992838841879a4922082),(1,p 0x196534c841c69638e1882)] ?_
  decide +kernel

theorem step38302 : Forces 13 101 9 [1,5,0,0,0,4,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step80269 : Forces 13 101 10 [1,5,8,0,0,4,3,0,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062278a41852082902),(1,p 0xcb2ca64a0e21061e68841842082102),(1,p 0x6594d321071a2908)] ?_
  decide +kernel

theorem step80270 : Forces 13 101 10 [1,5,8,9,0,4,3,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb2ca64a0e21061e3148),(1,p 0xcb2aa64a0e21061e3148)] ?_
  decide +kernel

theorem step80271 : Forces 13 101 10 [1,5,8,0,9,4,3,0,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step80272 : Forces 13 101 10 [1,5,8,0,0,4,3,9,0,0,0,2] [] Required := by
  refine priced 10007 [(313,p 0x65964c4a0624e31262689041872083902),(812,p 0x32caa4a5025271e48841842082102),(250,p 0xcb2a92940949c7922106),(188,p 0x196494a46922106),(249,p 0x65725291a2108)] ?_
  decide +kernel

theorem step140908 : Forces 13 101 11 [1,5,8,0,0,4,3,0,9,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step140909 : Forces 13 101 11 [1,5,8,10,0,4,3,0,9,0,0,2] [] Required := by
  refine priced 10003 [(323,p 0x32c98a49529071483111ca40e51852882942),(322,p 0x6593149264a0e25061e3148),(645,p 0x6593149264a0e21061e3148),(323,p 0x6592949264a0e21061e2948)] ?_
  decide +kernel

theorem step140910 : Forces 13 101 11 [1,5,8,0,10,4,3,0,9,0,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step140911 : Forces 13 101 11 [1,5,8,0,0,4,3,10,9,0,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step218545 : Forces 13 101 12 [1,5,8,0,0,4,3,0,9,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step218546 : Forces 13 101 12 [1,5,8,11,0,4,3,0,9,10,0,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step218547 : Forces 13 101 12 [1,5,8,0,11,4,3,0,9,10,0,2] [] Required := by
  refine priced 9998 [(357,p 0x19316a18b499310718830a41498e41872083902),(2857,p 0x18b5884202108)] ?_
  decide +kernel

theorem step218548 : Forces 13 101 12 [1,5,8,0,0,4,3,11,9,10,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step218549 : Forces 13 101 12 [1,5,8,0,0,4,3,0,9,10,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step140912 : Forces 13 101 11 [1,5,8,0,0,4,3,0,9,10,0,2] [] Required := by
  refine splitGap ?_ step218545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218546⟩, step218547⟩, True.intro⟩, True.intro⟩, step218548⟩, True.intro⟩, True.intro⟩, step218549⟩, True.intro⟩
  decide +kernel

theorem step140913 : Forces 13 101 11 [1,5,8,0,0,4,3,0,9,0,10,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step80273 : Forces 13 101 10 [1,5,8,0,0,4,3,0,9,0,0,2] [] Required := by
  refine splitGap ?_ step140908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140909⟩, step140910⟩, True.intro⟩, True.intro⟩, step140911⟩, True.intro⟩, step140912⟩, step140913⟩, True.intro⟩
  decide +kernel

theorem step80274 : Forces 13 101 10 [1,5,8,0,0,4,3,0,0,9,0,2] [] Required := by
  refine priced 10005 [(118,p 0x64c5a8cb25a0e29062688e41872083902),(353,p 0x64c5a8aa64a0e21061e58841842082102),(823,p 0x64c5a8aa6420e21061e58841842082102),(1059,p 0x19316a2a89083884187922106)] ?_
  decide +kernel

theorem step80275 : Forces 13 101 10 [1,5,8,0,0,4,3,0,0,0,9,2] [] Required := by
  refine priced 2 [(1,p 0x154d12107162108),(1,p 0x152529162108)] ?_
  decide +kernel

theorem step38303 : Forces 13 101 9 [1,5,8,0,0,4,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step80269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80270⟩, step80271⟩, True.intro⟩, True.intro⟩, step80272⟩, step80273⟩, step80274⟩, step80275⟩, True.intro⟩
  decide +kernel

end Pure13L101
