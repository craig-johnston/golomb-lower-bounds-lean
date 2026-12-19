import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40424 : Forces 13 101 9 [1,0,0,0,0,4,6,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step223406 : Forces 13 101 12 [1,8,0,0,0,4,6,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step316877 : Forces 13 101 13 [1,8,11,0,0,4,6,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step316878 : Forces 13 101 13 [1,8,11,12,0,4,6,0,3,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e3948)] ?_
  decide +kernel

theorem step386388 : Forces 13 101 14 [1,8,11,0,12,4,6,0,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423430 : Forces 13 101 15 [1,8,11,13,12,4,6,0,3,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step423431 : Forces 13 101 15 [1,8,11,13,12,4,6,14,3,0,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step423432 : Forces 13 101 15 [1,8,11,13,12,4,6,0,3,14,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step386389 : Forces 13 101 14 [1,8,11,13,12,4,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step423430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423431⟩, True.intro⟩, step423432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386390 : Forces 13 101 14 [1,8,11,0,12,4,6,13,3,0,5,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386391 : Forces 13 101 14 [1,8,11,0,12,4,6,0,3,13,5,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step316879 : Forces 13 101 13 [1,8,11,0,12,4,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step386388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386390⟩, True.intro⟩, step386391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316880 : Forces 13 101 13 [1,8,11,0,0,4,6,12,3,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e68841842082102)] ?_
  decide +kernel

theorem step316881 : Forces 13 101 13 [1,8,11,0,0,4,6,0,3,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step223407 : Forces 13 101 12 [1,8,11,0,0,4,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step316877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316878⟩, step316879⟩, True.intro⟩, True.intro⟩, step316880⟩, True.intro⟩, step316881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223408 : Forces 13 101 12 [1,8,0,11,0,4,6,0,3,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step316882 : Forces 13 101 13 [1,8,0,0,11,4,6,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step316883 : Forces 13 101 13 [1,8,12,0,11,4,6,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step316884 : Forces 13 101 13 [1,8,0,12,11,4,6,0,3,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step316885 : Forces 13 101 13 [1,8,0,0,11,4,6,12,3,0,5,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step316886 : Forces 13 101 13 [1,8,0,0,11,4,6,0,3,12,5,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step223409 : Forces 13 101 12 [1,8,0,0,11,4,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step316882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316883⟩, step316884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316885⟩, True.intro⟩, step316886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223410 : Forces 13 101 12 [1,8,0,0,0,4,6,11,3,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c5205a8e4cf2c418820c2),(588,p 0x3262923cd24418820c2),(1765,p 0x59218c6)] ?_
  decide +kernel

theorem step223411 : Forces 13 101 12 [1,8,0,0,0,4,6,0,3,11,5,2] [] Required := by
  refine priced 10000 [(455,p 0x54941c4a0c3cd24418820c2),(909,p 0x4c941c420c3cd24418820c2),(454,p 0x4c941c420c3cd24318818c2)] ?_
  decide +kernel

theorem step144887 : Forces 13 101 11 [1,8,0,0,0,4,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223407⟩, step223408⟩, step223409⟩, True.intro⟩, True.intro⟩, step223410⟩, True.intro⟩, step223411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83925 : Forces 13 101 10 [1,8,0,0,0,4,6,0,3,0,5,2] [] Required := by
  refine advance 5 7 ?_ step144887
  decide +kernel

theorem step40425 : Forces 13 101 9 [1,8,0,0,0,4,6,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step83925
  decide +kernel

theorem step83926 : Forces 13 101 10 [1,0,8,0,0,4,6,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step83927 : Forces 13 101 10 [1,9,8,0,0,4,6,0,3,0,5,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step83928 : Forces 13 101 10 [1,0,8,9,0,4,6,0,3,0,5,2] [] Required := by
  refine priced 10000 [(161,p 0x19314932520e25062639481ca3162882),(162,p 0x1931492a4a0e25061e314814a3122082),(483,p 0x193149264a0e25061e314814a3122082),(323,p 0xc98a493250710830f18a4122082),(484,p 0xc96a493250710830f18a4122082)] ?_
  decide +kernel

theorem step83929 : Forces 13 101 10 [1,0,8,0,9,4,6,0,3,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1931492a4a0e250610828f1883122082),(769,p 0xc98a493250710830d10830e1882),(1154,p 0xa1082)] ?_
  decide +kernel

theorem step83930 : Forces 13 101 10 [1,0,8,0,0,4,6,9,3,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520528e4cd1883122082),(555,p 0x64c52452903cd1483122082),(556,p 0x529434910830e1882),(277,p 0x34910830e1882)] ?_
  decide +kernel

theorem step83931 : Forces 13 101 10 [1,0,8,0,0,4,6,0,3,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step40426 : Forces 13 101 9 [1,0,8,0,0,4,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83927⟩, True.intro⟩, step83928⟩, step83929⟩, True.intro⟩, True.intro⟩, step83930⟩, True.intro⟩, step83931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40427 : Forces 13 101 9 [1,0,0,8,0,4,6,0,3,0,5,2] [] Required := by
  refine priced 10002 [(714,p 0x3262925c941c4a0c3c72906922082),(715,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step40428 : Forces 13 101 9 [1,0,0,0,8,4,6,0,3,0,5,2] [] Required := by
  refine priced 9998 [(357,p 0x32629264c41c620c29052679e3882),(357,p 0x193149264a0e21061e58e1882),(357,p 0xc98a49321071a48e1882),(1429,p 0x38a1082)] ?_
  decide +kernel

theorem step40429 : Forces 13 101 9 [1,0,0,0,0,4,6,8,3,0,5,2] [] Required := by
  refine priced 9999 [(86,p 0x326292314818a38c518ca68a24082),(29,p 0x326292314818a38c5189a68a24082),(86,p 0x326292314818a38c51899e79e3882),(891,p 0x64c52479a4922082),(431,p 0xc52869638e1882)] ?_
  decide +kernel

theorem step40430 : Forces 13 101 9 [1,0,0,0,0,4,6,0,3,8,5,2] [] Required := by
  refine priced 10001 [(417,p 0xa92838941879e4922082),(625,p 0x992838841879a4922082),(416,p 0x992838841879a48e1882),(209,p 0x4c841c79a48e1882),(208,p 0x4c841c69638e1882),(208,p 0x4c841c69638a1082)] ?_
  decide +kernel

theorem step18257 : Forces 13 101 8 [1,0,0,0,0,4,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40425⟩, step40426⟩, step40427⟩, step40428⟩, True.intro⟩, True.intro⟩, step40429⟩, True.intro⟩, step40430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8437 : Forces 13 101 7 [1,0,0,0,0,4,6,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18257
  decide +kernel

theorem step8438 : Forces 13 101 7 [1,0,0,0,0,4,0,6,3,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939899a6922082),(1,p 0x1238a1082)] ?_
  decide +kernel

theorem step8439 : Forces 13 101 7 [1,0,0,0,0,4,0,0,3,6,5,2] [] Required := by
  refine priced 9997 [(45,p 0x195cb3989a279a3082),(128,p 0x195cb3988a269a3082),(45,p 0x1954a39889e69a3082),(21,p 0x1944839889e6922082),(12,p 0x1944839889a4922082),(145,p 0x1944839879a4922082),(762,p 0x1544839879a4922082),(21,p 0x1544839879a48e1882),(157,p 0x1544839879a38e1882),(20,p 0x1344839879a38e1882),(140,p 0x1144839879a38e1882),(66,p 0x1144839869238e1882),(140,p 0x113c739869238e1882)] ?_
  decide +kernel

theorem step3226 : Forces 13 101 6 [1,0,0,0,0,0,4,0,3,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32c98a49925072689e5962882),(1,p 0x32c98a49325072279a4922082),(1,p 0xc98a51321071e69638e1882)] ?_
  decide +kernel

theorem step18258 : Forces 13 101 8 [1,5,0,0,0,0,4,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step40431 : Forces 13 101 9 [1,5,7,0,0,0,4,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step40432 : Forces 13 101 9 [1,5,7,8,0,0,4,0,3,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x65931492a4a0e4cf18a40a51852882942),(715,p 0xcb262924c941c89e3148),(357,p 0xcaa52924c941c7962948)] ?_
  decide +kernel

theorem step83932 : Forces 13 101 10 [1,5,7,0,8,0,4,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83933 : Forces 13 101 10 [1,5,7,9,8,0,4,0,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a493250722398a),(1,p 0x32c94a493250722398a)] ?_
  decide +kernel

theorem step83934 : Forces 13 101 10 [1,5,7,0,8,9,4,0,3,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step83935 : Forces 13 101 10 [1,5,7,0,8,0,4,9,3,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step83936 : Forces 13 101 10 [1,5,7,0,8,0,4,0,3,9,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step144888 : Forces 13 101 11 [1,5,7,0,8,0,4,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step144889 : Forces 13 101 11 [1,5,7,10,8,0,4,0,3,0,9,2] [] Required := by
  refine priced 9998 [(1034,p 0x1931492a4a0e4c73143188),(345,p 0xc96a49325071e318a),(345,p 0x2e52924c941c398c)] ?_
  decide +kernel

theorem step440739 : Forces 13 101 16 [1,5,7,0,8,10,4,0,3,0,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440740 : Forces 13 101 16 [1,5,7,15,8,10,4,0,3,0,9,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step440741 : Forces 13 101 16 [1,5,7,0,8,10,4,15,3,0,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step440742 : Forces 13 101 16 [1,5,7,0,8,10,4,0,3,15,9,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step423433 : Forces 13 101 15 [1,5,7,0,8,10,4,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step440739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440741⟩, True.intro⟩, step440742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386392 : Forces 13 101 14 [1,5,7,0,8,10,4,0,3,0,9,2] [] Required := by
  refine advance 5 7 ?_ step423433
  decide +kernel

theorem step316887 : Forces 13 101 13 [1,5,7,0,8,10,4,0,3,0,9,2] [] Required := by
  refine advance 0 3 ?_ step386392
  decide +kernel

theorem step223412 : Forces 13 101 12 [1,5,7,0,8,10,4,0,3,0,9,2] [] Required := by
  refine advance 1 3 ?_ step316887
  decide +kernel

theorem step144890 : Forces 13 101 11 [1,5,7,0,8,10,4,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step223412
  decide +kernel

theorem step144891 : Forces 13 101 11 [1,5,7,0,8,0,4,10,3,0,9,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step144892 : Forces 13 101 11 [1,5,7,0,8,0,4,0,3,10,9,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step83937 : Forces 13 101 10 [1,5,7,0,8,0,4,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144889⟩, True.intro⟩, step144890⟩, True.intro⟩, step144891⟩, True.intro⟩, step144892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40433 : Forces 13 101 9 [1,5,7,0,8,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83933⟩, True.intro⟩, step83934⟩, True.intro⟩, step83935⟩, True.intro⟩, step83936⟩, step83937⟩, True.intro⟩
  decide +kernel

theorem step40434 : Forces 13 101 9 [1,5,7,0,0,8,4,0,3,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step40435 : Forces 13 101 9 [1,5,7,0,0,0,4,8,3,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step40436 : Forces 13 101 9 [1,5,7,0,0,0,4,0,3,8,0,2] [] Required := by
  refine priced 10003 [(333,p 0x64c5a862d254a41c99e78a41852082902),(223,p 0x64c5a862d254a41c99e58841842082102),(1111,p 0x64c5a862d254941c79e58841842082102),(1555,p 0x1a294a)] ?_
  decide +kernel

theorem step83938 : Forces 13 101 10 [1,5,7,0,0,0,4,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step83939 : Forces 13 101 10 [1,5,7,9,0,0,4,0,3,0,8,2] [] Required := by
  refine priced 10002 [(714,p 0x1931492a4a0e4cf18a40a51852882942),(715,p 0x3262924c941c89e3148),(357,p 0x2a52924c941c7962948)] ?_
  decide +kernel

theorem step223413 : Forces 13 101 12 [1,5,7,0,9,0,4,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223414 : Forces 13 101 12 [1,5,7,11,9,0,4,0,3,0,8,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step423434 : Forces 13 101 15 [1,5,7,0,9,11,4,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step447975 : Forces 13 101 17 [1,5,7,14,9,11,4,0,3,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step447976 : Forces 13 101 17 [1,5,7,14,9,11,4,16,3,0,8,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step447977 : Forces 13 101 17 [1,5,7,14,9,11,4,0,3,16,8,2] [] Required := by
  refine collision 1 4 9 12 26 ?_
  decide +kernel

theorem step440743 : Forces 13 101 16 [1,5,7,14,9,11,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step447975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447976⟩, True.intro⟩, step447977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423435 : Forces 13 101 15 [1,5,7,14,9,11,4,0,3,0,8,2] [] Required := by
  refine advance 5 7 ?_ step440743
  decide +kernel

theorem step447978 : Forces 13 101 17 [1,5,7,0,9,11,4,14,3,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447979 : Forces 13 101 17 [1,5,7,16,9,11,4,14,3,0,8,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step447980 : Forces 13 101 17 [1,5,7,0,9,11,4,14,3,16,8,2] [] Required := by
  refine collision 4 7 9 11 24 ?_
  decide +kernel

theorem step440744 : Forces 13 101 16 [1,5,7,0,9,11,4,14,3,0,8,2] [] Required := by
  refine splitGap ?_ step447978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423436 : Forces 13 101 15 [1,5,7,0,9,11,4,14,3,0,8,2] [] Required := by
  refine advance 5 7 ?_ step440744
  decide +kernel

theorem step423437 : Forces 13 101 15 [1,5,7,0,9,11,4,0,3,14,8,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step386393 : Forces 13 101 14 [1,5,7,0,9,11,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step423434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423436⟩, True.intro⟩, step423437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316888 : Forces 13 101 13 [1,5,7,0,9,11,4,0,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step386393
  decide +kernel

theorem step223415 : Forces 13 101 12 [1,5,7,0,9,11,4,0,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step316888
  decide +kernel

theorem step223416 : Forces 13 101 12 [1,5,7,0,9,0,4,11,3,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48a520528e4c731458a41852082902),(2,p 0x14a5073182108)] ?_
  decide +kernel

theorem step223417 : Forces 13 101 12 [1,5,7,0,9,0,4,0,3,11,8,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step144893 : Forces 13 101 11 [1,5,7,0,9,0,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223414⟩, True.intro⟩, step223415⟩, True.intro⟩, step223416⟩, True.intro⟩, step223417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83940 : Forces 13 101 10 [1,5,7,0,9,0,4,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144893
  decide +kernel

theorem step83941 : Forces 13 101 10 [1,5,7,0,0,9,4,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step83942 : Forces 13 101 10 [1,5,7,0,0,0,4,9,3,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step83943 : Forces 13 101 10 [1,5,7,0,0,0,4,0,3,9,8,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step40437 : Forces 13 101 9 [1,5,7,0,0,0,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83939⟩, step83940⟩, step83941⟩, True.intro⟩, step83942⟩, True.intro⟩, step83943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18259 : Forces 13 101 8 [1,5,7,0,0,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40432⟩, step40433⟩, step40434⟩, True.intro⟩, step40435⟩, True.intro⟩, step40436⟩, step40437⟩, True.intro⟩
  decide +kernel

theorem step40438 : Forces 13 101 9 [1,5,0,7,0,0,4,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step40439 : Forces 13 101 9 [1,5,8,7,0,0,4,0,3,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x65931492a4a0e4cf18a40a51852882942),(715,p 0xcb262924c941c89e3148),(357,p 0xcaa52924c941c7962948)] ?_
  decide +kernel

theorem step40440 : Forces 13 101 9 [1,5,0,7,8,0,4,0,3,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492a520e4c731439882c518828c2),(1,p 0x65931492a520e4c731439882c418820c2)] ?_
  decide +kernel

theorem step40441 : Forces 13 101 9 [1,5,0,7,0,8,4,0,3,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x65931492a520e25061e39482c418820c2),(1,p 0x6593149264a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step40442 : Forces 13 101 9 [1,5,0,7,0,0,4,8,3,0,0,2] [] Required := by
  refine priced 9997 [(816,p 0x659314918a40a51c9a239482c518828c2),(204,p 0x32c98a48a52099e31482c418820c2),(204,p 0x1954a52489a294824418820c2),(409,p 0xc5ac318c)] ?_
  decide +kernel

theorem step40443 : Forces 13 101 9 [1,5,0,7,0,0,4,0,3,8,0,2] [] Required := by
  refine priced 10000 [(234,p 0x64c5a862d264a41c99e39482c518828c2),(235,p 0x64c5a862d264a41c99e39482c418820c2),(625,p 0x64c5a862d254941c89e39482c418820c2),(312,p 0x64c5a862d254941c79e314824418820c2),(313,p 0x316b1a294a)] ?_
  decide +kernel

theorem step83944 : Forces 13 101 10 [1,5,0,7,0,0,4,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step83945 : Forces 13 101 10 [1,5,9,7,0,0,4,0,3,0,8,2] [] Required := by
  refine priced 16 [(1,p 0x1931492a4a0e4cf1ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x2e52924c941c7962948)] ?_
  decide +kernel

theorem step223418 : Forces 13 101 12 [1,5,0,7,9,0,4,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223419 : Forces 13 101 12 [1,5,11,7,9,0,4,0,3,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step316889 : Forces 13 101 13 [1,5,0,7,9,11,4,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316890 : Forces 13 101 13 [1,5,12,7,9,11,4,0,3,0,8,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step316891 : Forces 13 101 13 [1,5,0,7,9,11,4,12,3,0,8,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step316892 : Forces 13 101 13 [1,5,0,7,9,11,4,0,3,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step223420 : Forces 13 101 12 [1,5,0,7,9,11,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316891⟩, True.intro⟩, step316892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223421 : Forces 13 101 12 [1,5,0,7,9,0,4,11,3,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step316893 : Forces 13 101 13 [1,5,0,7,9,0,4,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step316894 : Forces 13 101 13 [1,5,12,7,9,0,4,0,3,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step316895 : Forces 13 101 13 [1,5,0,7,9,12,4,0,3,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step316896 : Forces 13 101 13 [1,5,0,7,9,0,4,12,3,11,8,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step223422 : Forces 13 101 12 [1,5,0,7,9,0,4,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step316893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316894⟩, True.intro⟩, True.intro⟩, step316895⟩, True.intro⟩, step316896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144894 : Forces 13 101 11 [1,5,0,7,9,0,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223419⟩, True.intro⟩, True.intro⟩, step223420⟩, True.intro⟩, step223421⟩, True.intro⟩, step223422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83946 : Forces 13 101 10 [1,5,0,7,9,0,4,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144894
  decide +kernel

theorem step83947 : Forces 13 101 10 [1,5,0,7,0,9,4,0,3,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step83948 : Forces 13 101 10 [1,5,0,7,0,0,4,9,3,0,8,2] [] Required := by
  refine priced 10000 [(204,p 0x19314918a40c51caa6414834518828c2),(612,p 0x19314918a40b51c9a639482c518828c2),(613,p 0x294a1e294a24318818c2)] ?_
  decide +kernel

theorem step83949 : Forces 13 101 10 [1,5,0,7,0,0,4,0,3,9,8,2] [] Required := by
  refine priced 25 [(1,p 0x64a41c99e39482c418820c2),(3,p 0x54941c79e314824418820c2),(2,p 0x1a294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step40444 : Forces 13 101 9 [1,5,0,7,0,0,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83945⟩, True.intro⟩, step83946⟩, step83947⟩, True.intro⟩, step83948⟩, True.intro⟩, step83949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18260 : Forces 13 101 8 [1,5,0,7,0,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40439⟩, True.intro⟩, step40440⟩, step40441⟩, True.intro⟩, step40442⟩, True.intro⟩, step40443⟩, step40444⟩, True.intro⟩
  decide +kernel

end Pure13L101
