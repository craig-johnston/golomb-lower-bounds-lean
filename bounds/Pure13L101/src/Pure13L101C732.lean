import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31290 : Forces 13 101 9 [1,0,7,0,0,0,4,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step121426 : Forces 13 101 11 [1,8,7,0,0,0,4,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step193667 : Forces 13 101 12 [1,8,7,10,0,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step282280 : Forces 13 101 13 [1,8,7,10,11,0,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step282281 : Forces 13 101 13 [1,8,7,10,11,12,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step282282 : Forces 13 101 13 [1,8,7,10,11,0,4,12,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step282283 : Forces 13 101 13 [1,8,7,10,11,0,4,0,6,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193668 : Forces 13 101 12 [1,8,7,10,11,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282281⟩, True.intro⟩, step282282⟩, True.intro⟩, step282283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193669 : Forces 13 101 12 [1,8,7,10,0,11,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step193670 : Forces 13 101 12 [1,8,7,10,0,0,4,11,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step193671 : Forces 13 101 12 [1,8,7,10,0,0,4,0,6,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121427 : Forces 13 101 11 [1,8,7,10,0,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193668⟩, step193669⟩, True.intro⟩, step193670⟩, True.intro⟩, step193671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193672 : Forces 13 101 12 [1,8,7,0,10,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step282284 : Forces 13 101 13 [1,8,7,11,10,0,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step282285 : Forces 13 101 13 [1,8,7,11,10,12,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step282286 : Forces 13 101 13 [1,8,7,11,10,0,4,12,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step282287 : Forces 13 101 13 [1,8,7,11,10,0,4,0,6,12,2,3] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step193673 : Forces 13 101 12 [1,8,7,11,10,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282285⟩, True.intro⟩, step282286⟩, True.intro⟩, step282287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193674 : Forces 13 101 12 [1,8,7,0,10,11,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step193675 : Forces 13 101 12 [1,8,7,0,10,0,4,11,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step193676 : Forces 13 101 12 [1,8,7,0,10,0,4,0,6,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121428 : Forces 13 101 11 [1,8,7,0,10,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193673⟩, True.intro⟩, step193674⟩, True.intro⟩, step193675⟩, True.intro⟩, step193676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193677 : Forces 13 101 12 [1,8,7,0,0,10,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step282288 : Forces 13 101 13 [1,8,7,11,0,10,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step282289 : Forces 13 101 13 [1,8,7,11,12,10,4,0,6,0,2,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step282290 : Forces 13 101 13 [1,8,7,11,0,10,4,12,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step282291 : Forces 13 101 13 [1,8,7,11,0,10,4,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193678 : Forces 13 101 12 [1,8,7,11,0,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282289⟩, True.intro⟩, True.intro⟩, step282290⟩, True.intro⟩, step282291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282292 : Forces 13 101 13 [1,8,7,0,11,10,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step365112 : Forces 13 101 14 [1,8,7,12,11,10,4,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step365113 : Forces 13 101 14 [1,8,7,12,11,10,4,13,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step365114 : Forces 13 101 14 [1,8,7,12,11,10,4,0,6,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step282293 : Forces 13 101 13 [1,8,7,12,11,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step365112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365113⟩, True.intro⟩, step365114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282294 : Forces 13 101 13 [1,8,7,0,11,10,4,12,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step282295 : Forces 13 101 13 [1,8,7,0,11,10,4,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193679 : Forces 13 101 12 [1,8,7,0,11,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282294⟩, True.intro⟩, step282295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193680 : Forces 13 101 12 [1,8,7,0,0,10,4,11,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step193681 : Forces 13 101 12 [1,8,7,0,0,10,4,0,6,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121429 : Forces 13 101 11 [1,8,7,0,0,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193678⟩, step193679⟩, True.intro⟩, True.intro⟩, step193680⟩, True.intro⟩, step193681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121430 : Forces 13 101 11 [1,8,7,0,0,0,4,10,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step121431 : Forces 13 101 11 [1,8,7,0,0,0,4,0,6,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66271 : Forces 13 101 10 [1,8,7,0,0,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step121426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121427⟩, step121428⟩, step121429⟩, True.intro⟩, step121430⟩, True.intro⟩, step121431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31291 : Forces 13 101 9 [1,8,7,0,0,0,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66271
  decide +kernel

theorem step66272 : Forces 13 101 10 [1,0,7,8,0,0,4,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step193682 : Forces 13 101 12 [1,9,7,8,0,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step282296 : Forces 13 101 13 [1,9,7,8,11,0,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step282297 : Forces 13 101 13 [1,9,7,8,11,12,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step282298 : Forces 13 101 13 [1,9,7,8,11,0,4,12,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step282299 : Forces 13 101 13 [1,9,7,8,11,0,4,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193683 : Forces 13 101 12 [1,9,7,8,11,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282297⟩, True.intro⟩, step282298⟩, True.intro⟩, step282299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193684 : Forces 13 101 12 [1,9,7,8,0,11,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step193685 : Forces 13 101 12 [1,9,7,8,0,0,4,11,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step193686 : Forces 13 101 12 [1,9,7,8,0,0,4,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121432 : Forces 13 101 11 [1,9,7,8,0,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193683⟩, step193684⟩, True.intro⟩, step193685⟩, True.intro⟩, step193686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66273 : Forces 13 101 10 [1,9,7,8,0,0,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121432
  decide +kernel

theorem step66274 : Forces 13 101 10 [1,0,7,8,9,0,4,0,6,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66275 : Forces 13 101 10 [1,0,7,8,0,9,4,0,6,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step66276 : Forces 13 101 10 [1,0,7,8,0,0,4,9,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step66277 : Forces 13 101 10 [1,0,7,8,0,0,4,0,6,9,2,3] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step31292 : Forces 13 101 9 [1,0,7,8,0,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step66272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66273⟩, True.intro⟩, True.intro⟩, step66274⟩, step66275⟩, True.intro⟩, step66276⟩, True.intro⟩, step66277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66278 : Forces 13 101 10 [1,0,7,0,8,0,4,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step193687 : Forces 13 101 12 [1,9,7,0,8,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step282300 : Forces 13 101 13 [1,9,7,11,8,0,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step282301 : Forces 13 101 13 [1,9,7,11,8,12,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step282302 : Forces 13 101 13 [1,9,7,11,8,0,4,12,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step282303 : Forces 13 101 13 [1,9,7,11,8,0,4,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193688 : Forces 13 101 12 [1,9,7,11,8,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282301⟩, True.intro⟩, step282302⟩, True.intro⟩, step282303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282304 : Forces 13 101 13 [1,9,7,0,8,11,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step282305 : Forces 13 101 13 [1,9,7,12,8,11,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step282306 : Forces 13 101 13 [1,9,7,0,8,11,4,12,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step282307 : Forces 13 101 13 [1,9,7,0,8,11,4,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193689 : Forces 13 101 12 [1,9,7,0,8,11,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282306⟩, True.intro⟩, step282307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193690 : Forces 13 101 12 [1,9,7,0,8,0,4,11,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step193691 : Forces 13 101 12 [1,9,7,0,8,0,4,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121433 : Forces 13 101 11 [1,9,7,0,8,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193688⟩, True.intro⟩, step193689⟩, True.intro⟩, step193690⟩, True.intro⟩, step193691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66279 : Forces 13 101 10 [1,9,7,0,8,0,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121433
  decide +kernel

theorem step66280 : Forces 13 101 10 [1,0,7,9,8,0,4,0,6,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step121434 : Forces 13 101 11 [1,0,7,0,8,9,4,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step121435 : Forces 13 101 11 [1,10,7,0,8,9,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step121436 : Forces 13 101 11 [1,0,7,10,8,9,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step121437 : Forces 13 101 11 [1,0,7,0,8,9,4,10,6,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step121438 : Forces 13 101 11 [1,0,7,0,8,9,4,0,6,10,2,3] [] Required := by
  refine collision 4 7 8 12 21 ?_
  decide +kernel

theorem step66281 : Forces 13 101 10 [1,0,7,0,8,9,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step121434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121435⟩, True.intro⟩, step121436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121437⟩, True.intro⟩, step121438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66282 : Forces 13 101 10 [1,0,7,0,8,0,4,9,6,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66283 : Forces 13 101 10 [1,0,7,0,8,0,4,0,6,9,2,3] [] Required := by
  refine priced 10000 [(357,p 0x64c41c990628f1c83162882),(357,p 0x4c841c78e628d14830e1882),(1429,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step31293 : Forces 13 101 9 [1,0,7,0,8,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step66278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66279⟩, True.intro⟩, step66280⟩, True.intro⟩, step66281⟩, True.intro⟩, step66282⟩, True.intro⟩, step66283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66284 : Forces 13 101 10 [1,0,7,0,0,8,4,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step193692 : Forces 13 101 12 [1,9,7,0,0,8,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step193693 : Forces 13 101 12 [1,9,7,11,0,8,4,0,6,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c3c72902946),(834,p 0x3262924c941c4a0c3c52902946)] ?_
  decide +kernel

theorem step365115 : Forces 13 101 14 [1,9,7,0,11,8,4,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step412183 : Forces 13 101 15 [1,9,7,13,11,8,4,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step412184 : Forces 13 101 15 [1,9,7,13,11,8,4,14,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step412185 : Forces 13 101 15 [1,9,7,13,11,8,4,0,6,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365116 : Forces 13 101 14 [1,9,7,13,11,8,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step412183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412184⟩, True.intro⟩, step412185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365117 : Forces 13 101 14 [1,9,7,0,11,8,4,13,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step365118 : Forces 13 101 14 [1,9,7,0,11,8,4,0,6,13,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step282308 : Forces 13 101 13 [1,9,7,0,11,8,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step365115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365117⟩, True.intro⟩, step365118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193694 : Forces 13 101 12 [1,9,7,0,11,8,4,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step282308
  decide +kernel

theorem step193695 : Forces 13 101 12 [1,9,7,0,0,8,4,11,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step193696 : Forces 13 101 12 [1,9,7,0,0,8,4,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121439 : Forces 13 101 11 [1,9,7,0,0,8,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193693⟩, step193694⟩, True.intro⟩, True.intro⟩, step193695⟩, True.intro⟩, step193696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66285 : Forces 13 101 10 [1,9,7,0,0,8,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121439
  decide +kernel

theorem step66286 : Forces 13 101 10 [1,0,7,9,0,8,4,0,6,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step121440 : Forces 13 101 11 [1,0,7,0,9,8,4,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step121441 : Forces 13 101 11 [1,10,7,0,9,8,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step121442 : Forces 13 101 11 [1,0,7,10,9,8,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step121443 : Forces 13 101 11 [1,0,7,0,9,8,4,10,6,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step121444 : Forces 13 101 11 [1,0,7,0,9,8,4,0,6,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step66287 : Forces 13 101 10 [1,0,7,0,9,8,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step121440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121441⟩, True.intro⟩, step121442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121443⟩, True.intro⟩, step121444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66288 : Forces 13 101 10 [1,0,7,0,0,8,4,9,6,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x19314918a40c51c528c4d11c83162882),(454,p 0x325a923cb1083122082),(909,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step66289 : Forces 13 101 10 [1,0,7,0,0,8,4,0,6,9,2,3] [] Required := by
  refine priced 9998 [(294,p 0x64a41c4a0c44f1883122082),(882,p 0x4c841c420c3cb10830e1882),(883,p 0x22420e34910830a1082),(588,p 0x421034910830a1082),(882,p 0x42102c910830a1082)] ?_
  decide +kernel

theorem step31294 : Forces 13 101 9 [1,0,7,0,0,8,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step66284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66285⟩, True.intro⟩, step66286⟩, step66287⟩, True.intro⟩, True.intro⟩, step66288⟩, True.intro⟩, step66289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31295 : Forces 13 101 9 [1,0,7,0,0,0,4,8,6,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x326292314818a3934cf1883162882),(555,p 0x16a50f2c910830e1882),(371,p 0xf2c910830e1882),(185,p 0x14a50a1082)] ?_
  decide +kernel

theorem step31296 : Forces 13 101 9 [1,0,7,0,0,0,4,0,6,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step14203 : Forces 13 101 8 [1,0,7,0,0,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step31290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31291⟩, True.intro⟩, step31292⟩, step31293⟩, step31294⟩, True.intro⟩, step31295⟩, True.intro⟩, step31296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31297 : Forces 13 101 9 [1,0,0,7,0,0,4,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step121445 : Forces 13 101 11 [1,8,0,7,0,0,4,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step193697 : Forces 13 101 12 [1,8,10,7,0,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step193698 : Forces 13 101 12 [1,8,10,7,11,0,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step282309 : Forces 13 101 13 [1,8,10,7,0,11,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step282310 : Forces 13 101 13 [1,8,10,7,12,11,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step282311 : Forces 13 101 13 [1,8,10,7,0,11,4,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step282312 : Forces 13 101 13 [1,8,10,7,0,11,4,0,6,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193699 : Forces 13 101 12 [1,8,10,7,0,11,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282310⟩, True.intro⟩, True.intro⟩, step282311⟩, True.intro⟩, step282312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193700 : Forces 13 101 12 [1,8,10,7,0,0,4,11,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step193701 : Forces 13 101 12 [1,8,10,7,0,0,4,0,6,11,2,3] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step121446 : Forces 13 101 11 [1,8,10,7,0,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193698⟩, step193699⟩, True.intro⟩, step193700⟩, True.intro⟩, step193701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193702 : Forces 13 101 12 [1,8,0,7,10,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step282313 : Forces 13 101 13 [1,8,11,7,10,0,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step282314 : Forces 13 101 13 [1,8,11,7,10,12,4,0,6,0,2,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step282315 : Forces 13 101 13 [1,8,11,7,10,0,4,12,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step282316 : Forces 13 101 13 [1,8,11,7,10,0,4,0,6,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193703 : Forces 13 101 12 [1,8,11,7,10,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282314⟩, True.intro⟩, step282315⟩, True.intro⟩, step282316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282317 : Forces 13 101 13 [1,8,0,7,10,11,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step282318 : Forces 13 101 13 [1,8,12,7,10,11,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step282319 : Forces 13 101 13 [1,8,0,7,10,11,4,12,6,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step282320 : Forces 13 101 13 [1,8,0,7,10,11,4,0,6,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193704 : Forces 13 101 12 [1,8,0,7,10,11,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282319⟩, True.intro⟩, step282320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193705 : Forces 13 101 12 [1,8,0,7,10,0,4,11,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step193706 : Forces 13 101 12 [1,8,0,7,10,0,4,0,6,11,2,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step121447 : Forces 13 101 11 [1,8,0,7,10,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193703⟩, True.intro⟩, True.intro⟩, step193704⟩, True.intro⟩, step193705⟩, True.intro⟩, step193706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193707 : Forces 13 101 12 [1,8,0,7,0,10,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step282321 : Forces 13 101 13 [1,8,11,7,0,10,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step282322 : Forces 13 101 13 [1,8,11,7,12,10,4,0,6,0,2,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step282323 : Forces 13 101 13 [1,8,11,7,0,10,4,12,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step282324 : Forces 13 101 13 [1,8,11,7,0,10,4,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193708 : Forces 13 101 12 [1,8,11,7,0,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282322⟩, True.intro⟩, True.intro⟩, step282323⟩, True.intro⟩, step282324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282325 : Forces 13 101 13 [1,8,0,7,11,10,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step282326 : Forces 13 101 13 [1,8,12,7,11,10,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step282327 : Forces 13 101 13 [1,8,0,7,11,10,4,12,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step282328 : Forces 13 101 13 [1,8,0,7,11,10,4,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193709 : Forces 13 101 12 [1,8,0,7,11,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282327⟩, True.intro⟩, step282328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282329 : Forces 13 101 13 [1,8,0,7,0,10,4,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step282330 : Forces 13 101 13 [1,8,12,7,0,10,4,11,6,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step282331 : Forces 13 101 13 [1,8,0,7,12,10,4,11,6,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step282332 : Forces 13 101 13 [1,8,0,7,0,10,4,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step193710 : Forces 13 101 12 [1,8,0,7,0,10,4,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step282329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282330⟩, True.intro⟩, step282331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193711 : Forces 13 101 12 [1,8,0,7,0,10,4,0,6,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e294824318818c2)] ?_
  decide +kernel

theorem step121448 : Forces 13 101 11 [1,8,0,7,0,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193708⟩, True.intro⟩, step193709⟩, True.intro⟩, True.intro⟩, step193710⟩, True.intro⟩, step193711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193712 : Forces 13 101 12 [1,8,0,7,0,0,4,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step193713 : Forces 13 101 12 [1,8,11,7,0,0,4,10,6,0,2,3] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step282333 : Forces 13 101 13 [1,8,0,7,11,0,4,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step282334 : Forces 13 101 13 [1,8,12,7,11,0,4,10,6,0,2,3] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step282335 : Forces 13 101 13 [1,8,0,7,11,12,4,10,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step282336 : Forces 13 101 13 [1,8,0,7,11,0,4,10,6,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193714 : Forces 13 101 12 [1,8,0,7,11,0,4,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step282333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282334⟩, True.intro⟩, True.intro⟩, step282335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282337 : Forces 13 101 13 [1,8,0,7,0,11,4,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step282338 : Forces 13 101 13 [1,8,12,7,0,11,4,10,6,0,2,3] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step282339 : Forces 13 101 13 [1,8,0,7,12,11,4,10,6,0,2,3] [] Required := by
  refine priced 9996 [(417,p 0xc98a48c520628e3c518828c2),(416,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step282340 : Forces 13 101 13 [1,8,0,7,0,11,4,10,6,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193715 : Forces 13 101 12 [1,8,0,7,0,11,4,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step282337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282338⟩, True.intro⟩, step282339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193716 : Forces 13 101 12 [1,8,0,7,0,0,4,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step121449 : Forces 13 101 11 [1,8,0,7,0,0,4,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step193712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193713⟩, True.intro⟩, step193714⟩, step193715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121450 : Forces 13 101 11 [1,8,0,7,0,0,4,0,6,10,2,3] [] Required := by
  refine priced 8 [(1,p 0x4c941c79e314824318818c2),(1,p 0x4c941c79a294824318818c2)] ?_
  decide +kernel

theorem step66290 : Forces 13 101 10 [1,8,0,7,0,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step121445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121446⟩, True.intro⟩, step121447⟩, step121448⟩, True.intro⟩, step121449⟩, True.intro⟩, step121450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31298 : Forces 13 101 9 [1,8,0,7,0,0,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66290
  decide +kernel

theorem step66291 : Forces 13 101 10 [1,0,8,7,0,0,4,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step193717 : Forces 13 101 12 [1,9,8,7,0,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step193718 : Forces 13 101 12 [1,9,8,7,11,0,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step193719 : Forces 13 101 12 [1,9,8,7,0,11,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step193720 : Forces 13 101 12 [1,9,8,7,0,0,4,11,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step193721 : Forces 13 101 12 [1,9,8,7,0,0,4,0,6,11,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step121451 : Forces 13 101 11 [1,9,8,7,0,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193718⟩, step193719⟩, True.intro⟩, step193720⟩, True.intro⟩, step193721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66292 : Forces 13 101 10 [1,9,8,7,0,0,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121451
  decide +kernel

theorem step66293 : Forces 13 101 10 [1,0,8,7,9,0,4,0,6,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66294 : Forces 13 101 10 [1,0,8,7,0,9,4,0,6,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step66295 : Forces 13 101 10 [1,0,8,7,0,0,4,9,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step66296 : Forces 13 101 10 [1,0,8,7,0,0,4,0,6,9,2,3] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step31299 : Forces 13 101 9 [1,0,8,7,0,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step66291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66292⟩, True.intro⟩, True.intro⟩, step66293⟩, step66294⟩, True.intro⟩, step66295⟩, True.intro⟩, step66296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66297 : Forces 13 101 10 [1,0,0,7,8,0,4,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step193722 : Forces 13 101 12 [1,9,0,7,8,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step282341 : Forces 13 101 13 [1,9,11,7,8,0,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step282342 : Forces 13 101 13 [1,9,11,7,8,12,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step282343 : Forces 13 101 13 [1,9,11,7,8,0,4,12,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step282344 : Forces 13 101 13 [1,9,11,7,8,0,4,0,6,12,2,3] [] Required := by
  refine collision 1 3 8 11 20 ?_
  decide +kernel

theorem step193723 : Forces 13 101 12 [1,9,11,7,8,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282342⟩, True.intro⟩, step282343⟩, True.intro⟩, step282344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193724 : Forces 13 101 12 [1,9,0,7,8,11,4,0,6,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step193725 : Forces 13 101 12 [1,9,0,7,8,0,4,11,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step193726 : Forces 13 101 12 [1,9,0,7,8,0,4,0,6,11,2,3] [] Required := by
  refine priced 10001 [(345,p 0x32620e4c831439882c518828c2),(1379,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step121452 : Forces 13 101 11 [1,9,0,7,8,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193723⟩, True.intro⟩, True.intro⟩, step193724⟩, True.intro⟩, step193725⟩, True.intro⟩, step193726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66298 : Forces 13 101 10 [1,9,0,7,8,0,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121452
  decide +kernel

theorem step66299 : Forces 13 101 10 [1,0,9,7,8,0,4,0,6,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66300 : Forces 13 101 10 [1,0,0,7,8,9,4,0,6,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step66301 : Forces 13 101 10 [1,0,0,7,8,0,4,9,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step66302 : Forces 13 101 10 [1,0,0,7,8,0,4,0,6,9,2,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step31300 : Forces 13 101 9 [1,0,0,7,8,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step66297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66298⟩, step66299⟩, True.intro⟩, True.intro⟩, step66300⟩, True.intro⟩, step66301⟩, True.intro⟩, step66302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31301 : Forces 13 101 9 [1,0,0,7,0,8,4,0,6,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step31302 : Forces 13 101 9 [1,0,0,7,0,0,4,8,6,0,2,3] [] Required := by
  refine priced 9998 [(278,p 0x326292314818a3934c82907962882),(555,p 0x326292314818a3934472906962882),(834,p 0x631838a1082),(555,p 0x38a1082)] ?_
  decide +kernel

theorem step31303 : Forces 13 101 9 [1,0,0,7,0,0,4,0,6,8,2,3] [] Required := by
  refine priced 9998 [(204,p 0xc9683934472905962882),(204,p 0xc9683934472905922082),(204,p 0xc9683913c72905922082),(408,p 0x990838f34529048e1882),(1837,p 0x10840f2c529048a1082)] ?_
  decide +kernel

theorem step14204 : Forces 13 101 8 [1,0,0,7,0,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step31297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31298⟩, step31299⟩, True.intro⟩, step31300⟩, step31301⟩, True.intro⟩, step31302⟩, True.intro⟩, step31303⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
