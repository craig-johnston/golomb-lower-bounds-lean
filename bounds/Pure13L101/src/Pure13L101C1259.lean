import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step79071 : Forces 13 101 10 [1,0,0,0,0,3,5,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step216516 : Forces 13 101 12 [1,9,0,0,0,3,5,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step309330 : Forces 13 101 13 [1,9,11,0,0,3,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step309331 : Forces 13 101 13 [1,9,11,12,0,3,5,0,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e3948)] ?_
  decide +kernel

theorem step309332 : Forces 13 101 13 [1,9,11,0,12,3,5,0,7,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step309333 : Forces 13 101 13 [1,9,11,0,0,3,5,12,7,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step309334 : Forces 13 101 13 [1,9,11,0,0,3,5,0,7,12,4,2] [] Required := by
  refine priced 5 [(1,p 0x992838841879a2106)] ?_
  decide +kernel

theorem step216517 : Forces 13 101 12 [1,9,11,0,0,3,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step309330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309331⟩, step309332⟩, True.intro⟩, True.intro⟩, step309333⟩, True.intro⟩, step309334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216518 : Forces 13 101 12 [1,9,0,11,0,3,5,0,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step309335 : Forces 13 101 13 [1,9,0,0,11,3,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step381182 : Forces 13 101 14 [1,9,12,0,11,3,5,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step439479 : Forces 13 101 16 [1,9,12,13,11,3,5,0,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439480 : Forces 13 101 16 [1,9,12,13,11,3,5,15,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step439481 : Forces 13 101 16 [1,9,12,13,11,3,5,0,7,15,4,2] [] Required := by
  refine collision 1 3 9 12 21 ?_
  decide +kernel

theorem step420570 : Forces 13 101 15 [1,9,12,13,11,3,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step439479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439480⟩, True.intro⟩, step439481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381183 : Forces 13 101 14 [1,9,12,13,11,3,5,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step420570
  decide +kernel

theorem step381184 : Forces 13 101 14 [1,9,12,0,11,3,5,13,7,0,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step381185 : Forces 13 101 14 [1,9,12,0,11,3,5,0,7,13,4,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step309336 : Forces 13 101 13 [1,9,12,0,11,3,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step381182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381184⟩, True.intro⟩, step381185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309337 : Forces 13 101 13 [1,9,0,12,11,3,5,0,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c24318818c2)] ?_
  decide +kernel

theorem step309338 : Forces 13 101 13 [1,9,0,0,11,3,5,12,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step309339 : Forces 13 101 13 [1,9,0,0,11,3,5,0,7,12,4,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step216519 : Forces 13 101 12 [1,9,0,0,11,3,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step309335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309336⟩, step309337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309338⟩, True.intro⟩, step309339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216520 : Forces 13 101 12 [1,9,0,0,0,3,5,11,7,0,4,2] [] Required := by
  refine priced 10000 [(122,p 0x19314918a40c51c628c55344718838c2),(366,p 0x32629244f24418820c2),(610,p 0x3262923cd24418820c2),(365,p 0x3262923cd24318818c2)] ?_
  decide +kernel

theorem step216521 : Forces 13 101 12 [1,9,0,0,0,3,5,0,7,11,4,2] [] Required := by
  refine priced 11 [(1,p 0x4c941c420c3cd24418820c2),(1,p 0x4c941c420c3cb24318818c2),(1,p 0x842069218c6)] ?_
  decide +kernel

theorem step139430 : Forces 13 101 11 [1,9,0,0,0,3,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step216516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216517⟩, step216518⟩, step216519⟩, True.intro⟩, True.intro⟩, step216520⟩, True.intro⟩, step216521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79072 : Forces 13 101 10 [1,9,0,0,0,3,5,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139430
  decide +kernel

theorem step139431 : Forces 13 101 11 [1,0,9,0,0,3,5,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step309340 : Forces 13 101 13 [1,10,9,0,0,3,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step309341 : Forces 13 101 13 [1,10,9,12,0,3,5,0,7,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c3c72902946),(834,p 0x193149264a0e25061e3148)] ?_
  decide +kernel

theorem step309342 : Forces 13 101 13 [1,10,9,0,12,3,5,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step309343 : Forces 13 101 13 [1,10,9,0,0,3,5,12,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step309344 : Forces 13 101 13 [1,10,9,0,0,3,5,0,7,12,4,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step216522 : Forces 13 101 12 [1,10,9,0,0,3,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step309340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309341⟩, step309342⟩, True.intro⟩, True.intro⟩, step309343⟩, True.intro⟩, step309344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139432 : Forces 13 101 11 [1,10,9,0,0,3,5,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step216522
  decide +kernel

theorem step139433 : Forces 13 101 11 [1,0,9,10,0,3,5,0,7,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step139434 : Forces 13 101 11 [1,0,9,0,10,3,5,0,7,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e250610828f1883122082),(1,p 0xc98a493250710830d10830e1882)] ?_
  decide +kernel

theorem step139435 : Forces 13 101 11 [1,0,9,0,0,3,5,10,7,0,4,2] [] Required := by
  refine priced 10007 [(233,p 0x19314918a40c51c628c55320831e3882),(814,p 0x3262923cd1083122082),(348,p 0x3252923c910830e1882)] ?_
  decide +kernel

theorem step139436 : Forces 13 101 11 [1,0,9,0,0,3,5,0,7,10,4,2] [] Required := by
  refine priced 50 [(2,p 0x54941c4a0c3cf1883122082),(3,p 0x4c941c420c3cd1083122082),(1,p 0x4c941c420c3cb10830e1882),(3,p 0x4c841c420c3cb10830e1882),(1,p 0x4c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step79073 : Forces 13 101 10 [1,0,9,0,0,3,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step139431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139432⟩, True.intro⟩, step139433⟩, step139434⟩, True.intro⟩, True.intro⟩, step139435⟩, True.intro⟩, step139436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79074 : Forces 13 101 10 [1,0,0,9,0,3,5,0,7,0,4,2] [] Required := by
  refine priced 9999 [(385,p 0x32629254941c4a0c4472906922082),(384,p 0x32629254941c4a0c3c72904922082),(385,p 0x3262924c941c4a0c3c72904922082),(384,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step79075 : Forces 13 101 10 [1,0,0,0,9,3,5,0,7,0,4,2] [] Required := by
  refine priced 9998 [(208,p 0x32629264c41c620c29052679e3882),(417,p 0x32629254941c4a0c21051e6922082),(625,p 0x19314926420e21061a48e1882),(1042,p 0x38a1082)] ?_
  decide +kernel

theorem step79076 : Forces 13 101 10 [1,0,0,0,0,3,5,9,7,0,4,2] [] Required := by
  refine priced 10006 [(132,p 0x326292314818a38c518ca699e3882),(263,p 0x64c52489a4922082),(789,p 0x64c52479a4922082),(263,p 0x64b52479a48e1882)] ?_
  decide +kernel

theorem step79077 : Forces 13 101 10 [1,0,0,0,0,3,5,0,7,9,4,2] [] Required := by
  refine priced 10005 [(152,p 0xc98838b41899e7922082),(909,p 0x992838841879a4922082),(757,p 0x990838841879a48e1882)] ?_
  decide +kernel

theorem step37569 : Forces 13 101 9 [1,0,0,0,0,3,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step79071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79072⟩, step79073⟩, step79074⟩, step79075⟩, True.intro⟩, True.intro⟩, step79076⟩, True.intro⟩, step79077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16880 : Forces 13 101 8 [1,0,0,0,0,3,5,0,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step37569
  decide +kernel

theorem step16881 : Forces 13 101 8 [1,0,0,0,0,3,5,0,0,7,4,2] [] Required := by
  refine priced 10000 [(1818,p 0x32990838841879a48e1882),(455,p 0x26890838841869248a1082),(454,p 0x4d121071238a1082),(455,p 0x21081238a1082),(909,p 0x1218c6)] ?_
  decide +kernel

theorem step16882 : Forces 13 101 8 [1,0,0,0,0,3,0,5,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step79078 : Forces 13 101 10 [1,7,0,0,0,3,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step139437 : Forces 13 101 11 [1,7,9,0,0,3,0,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step216523 : Forces 13 101 12 [1,7,9,10,0,3,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step216524 : Forces 13 101 12 [1,7,9,10,11,3,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(909,p 0x1964c4a0992730839439c8),(455,p 0x65325282241cc)] ?_
  decide +kernel

theorem step216525 : Forces 13 101 12 [1,7,9,10,0,3,11,5,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step216526 : Forces 13 101 12 [1,7,9,10,0,3,0,5,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step216527 : Forces 13 101 12 [1,7,9,10,0,3,0,5,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step139438 : Forces 13 101 11 [1,7,9,10,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216524⟩, True.intro⟩, step216525⟩, True.intro⟩, step216526⟩, step216527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216528 : Forces 13 101 12 [1,7,9,0,10,3,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step309345 : Forces 13 101 13 [1,7,9,11,10,3,0,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step309346 : Forces 13 101 13 [1,7,9,11,10,3,12,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step309347 : Forces 13 101 13 [1,7,9,11,10,3,0,5,12,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step309348 : Forces 13 101 13 [1,7,9,11,10,3,0,5,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216529 : Forces 13 101 12 [1,7,9,11,10,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step309345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309346⟩, True.intro⟩, step309347⟩, step309348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216530 : Forces 13 101 12 [1,7,9,0,10,3,11,5,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step216531 : Forces 13 101 12 [1,7,9,0,10,3,0,5,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step216532 : Forces 13 101 12 [1,7,9,0,10,3,0,5,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step139439 : Forces 13 101 11 [1,7,9,0,10,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216529⟩, True.intro⟩, True.intro⟩, step216530⟩, True.intro⟩, step216531⟩, step216532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139440 : Forces 13 101 11 [1,7,9,0,0,3,10,5,0,0,4,2] [] Required := by
  refine priced 2 [(1,p 0x174c94a06922106)] ?_
  decide +kernel

theorem step216533 : Forces 13 101 12 [1,7,9,0,0,3,0,5,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step309349 : Forces 13 101 13 [1,7,9,11,0,3,0,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309350 : Forces 13 101 13 [1,7,9,11,12,3,0,5,10,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step309351 : Forces 13 101 13 [1,7,9,11,0,3,12,5,10,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step309352 : Forces 13 101 13 [1,7,9,11,0,3,0,5,10,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216534 : Forces 13 101 12 [1,7,9,11,0,3,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step309349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309350⟩, True.intro⟩, step309351⟩, True.intro⟩, True.intro⟩, step309352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309353 : Forces 13 101 13 [1,7,9,0,11,3,0,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step381186 : Forces 13 101 14 [1,7,9,12,11,3,0,5,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step381187 : Forces 13 101 14 [1,7,9,12,11,3,13,5,10,0,4,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step381188 : Forces 13 101 14 [1,7,9,12,11,3,0,5,10,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step309354 : Forces 13 101 13 [1,7,9,12,11,3,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step381186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381187⟩, True.intro⟩, True.intro⟩, step381188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309355 : Forces 13 101 13 [1,7,9,0,11,3,12,5,10,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step309356 : Forces 13 101 13 [1,7,9,0,11,3,0,5,10,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216535 : Forces 13 101 12 [1,7,9,0,11,3,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step309353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309354⟩, True.intro⟩, True.intro⟩, step309355⟩, True.intro⟩, True.intro⟩, step309356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216536 : Forces 13 101 12 [1,7,9,0,0,3,11,5,10,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step216537 : Forces 13 101 12 [1,7,9,0,0,3,0,5,10,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step139441 : Forces 13 101 11 [1,7,9,0,0,3,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step216533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216534⟩, step216535⟩, True.intro⟩, step216536⟩, True.intro⟩, True.intro⟩, step216537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139442 : Forces 13 101 11 [1,7,9,0,0,3,0,5,0,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step79079 : Forces 13 101 10 [1,7,9,0,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step139437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139438⟩, step139439⟩, True.intro⟩, step139440⟩, True.intro⟩, step139441⟩, step139442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139443 : Forces 13 101 11 [1,7,0,9,0,3,0,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216538 : Forces 13 101 12 [1,7,10,9,0,3,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step216539 : Forces 13 101 12 [1,7,10,9,11,3,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(909,p 0x1964c4a0992730839439c8),(455,p 0x65325282241cc)] ?_
  decide +kernel

theorem step216540 : Forces 13 101 12 [1,7,10,9,0,3,11,5,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step309357 : Forces 13 101 13 [1,7,10,9,0,3,0,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309358 : Forces 13 101 13 [1,7,10,9,12,3,0,5,11,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step309359 : Forces 13 101 13 [1,7,10,9,0,3,12,5,11,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step309360 : Forces 13 101 13 [1,7,10,9,0,3,0,5,11,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step216541 : Forces 13 101 12 [1,7,10,9,0,3,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step309357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309358⟩, True.intro⟩, step309359⟩, True.intro⟩, True.intro⟩, step309360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216542 : Forces 13 101 12 [1,7,10,9,0,3,0,5,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step139444 : Forces 13 101 11 [1,7,10,9,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216539⟩, True.intro⟩, step216540⟩, True.intro⟩, step216541⟩, step216542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216543 : Forces 13 101 12 [1,7,0,9,10,3,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step216544 : Forces 13 101 12 [1,7,11,9,10,3,0,5,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step216545 : Forces 13 101 12 [1,7,0,9,10,3,11,5,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step309361 : Forces 13 101 13 [1,7,0,9,10,3,0,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step309362 : Forces 13 101 13 [1,7,12,9,10,3,0,5,11,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step309363 : Forces 13 101 13 [1,7,0,9,10,3,12,5,11,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0x19314918a40a51c528c34618830c2),(323,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step309364 : Forces 13 101 13 [1,7,0,9,10,3,0,5,11,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step216546 : Forces 13 101 12 [1,7,0,9,10,3,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step309361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309363⟩, True.intro⟩, True.intro⟩, step309364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309365 : Forces 13 101 13 [1,7,0,9,10,3,0,5,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step309366 : Forces 13 101 13 [1,7,12,9,10,3,0,5,0,11,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step309367 : Forces 13 101 13 [1,7,0,9,10,3,12,5,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step309368 : Forces 13 101 13 [1,7,0,9,10,3,0,5,12,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step216547 : Forces 13 101 12 [1,7,0,9,10,3,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step309365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309367⟩, True.intro⟩, step309368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139445 : Forces 13 101 11 [1,7,0,9,10,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216545⟩, True.intro⟩, step216546⟩, step216547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216548 : Forces 13 101 12 [1,7,0,9,0,3,10,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step216549 : Forces 13 101 12 [1,7,11,9,0,3,10,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step309369 : Forces 13 101 13 [1,7,0,9,11,3,10,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step309370 : Forces 13 101 13 [1,7,12,9,11,3,10,5,0,0,4,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step309371 : Forces 13 101 13 [1,7,0,9,11,3,10,5,12,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0x19314918a40a51c528c34618830c2),(323,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step309372 : Forces 13 101 13 [1,7,0,9,11,3,10,5,0,12,4,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step216550 : Forces 13 101 12 [1,7,0,9,11,3,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step309369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309371⟩, step309372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309373 : Forces 13 101 13 [1,7,0,9,0,3,10,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309374 : Forces 13 101 13 [1,7,12,9,0,3,10,5,11,0,4,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step309375 : Forces 13 101 13 [1,7,0,9,12,3,10,5,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step309376 : Forces 13 101 13 [1,7,0,9,0,3,10,5,11,12,4,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step216551 : Forces 13 101 12 [1,7,0,9,0,3,10,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step309373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309374⟩, True.intro⟩, step309375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216552 : Forces 13 101 12 [1,7,0,9,0,3,10,5,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step139446 : Forces 13 101 11 [1,7,0,9,0,3,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216549⟩, True.intro⟩, step216550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216551⟩, step216552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216553 : Forces 13 101 12 [1,7,0,9,0,3,0,5,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309377 : Forces 13 101 13 [1,7,11,9,0,3,0,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309378 : Forces 13 101 13 [1,7,11,9,12,3,0,5,10,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step309379 : Forces 13 101 13 [1,7,11,9,0,3,12,5,10,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step309380 : Forces 13 101 13 [1,7,11,9,0,3,0,5,10,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step216554 : Forces 13 101 12 [1,7,11,9,0,3,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step309377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309378⟩, True.intro⟩, step309379⟩, True.intro⟩, True.intro⟩, step309380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309381 : Forces 13 101 13 [1,7,0,9,11,3,0,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step309382 : Forces 13 101 13 [1,7,12,9,11,3,0,5,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step309383 : Forces 13 101 13 [1,7,0,9,11,3,12,5,10,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step381189 : Forces 13 101 14 [1,7,0,9,11,3,0,5,10,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step381190 : Forces 13 101 14 [1,7,13,9,11,3,0,5,10,12,4,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step381191 : Forces 13 101 14 [1,7,0,9,11,3,13,5,10,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step309384 : Forces 13 101 13 [1,7,0,9,11,3,0,5,10,12,4,2] [] Required := by
  refine splitGap ?_ step381189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216555 : Forces 13 101 12 [1,7,0,9,11,3,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step309381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309383⟩, True.intro⟩, True.intro⟩, step309384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309385 : Forces 13 101 13 [1,7,0,9,0,3,11,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309386 : Forces 13 101 13 [1,7,12,9,0,3,11,5,10,0,4,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step309387 : Forces 13 101 13 [1,7,0,9,12,3,11,5,10,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step309388 : Forces 13 101 13 [1,7,0,9,0,3,11,5,10,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step216556 : Forces 13 101 12 [1,7,0,9,0,3,11,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step309385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309386⟩, True.intro⟩, step309387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216557 : Forces 13 101 12 [1,7,0,9,0,3,0,5,10,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step139447 : Forces 13 101 11 [1,7,0,9,0,3,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step216553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216554⟩, True.intro⟩, step216555⟩, True.intro⟩, step216556⟩, True.intro⟩, True.intro⟩, step216557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216558 : Forces 13 101 12 [1,7,0,9,0,3,0,5,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309389 : Forces 13 101 13 [1,7,11,9,0,3,0,5,0,10,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step381192 : Forces 13 101 14 [1,7,11,9,12,3,0,5,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step381193 : Forces 13 101 14 [1,7,11,9,12,3,13,5,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step381194 : Forces 13 101 14 [1,7,11,9,12,3,0,5,13,10,4,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step309390 : Forces 13 101 13 [1,7,11,9,12,3,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step381192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381193⟩, True.intro⟩, step381194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309391 : Forces 13 101 13 [1,7,11,9,0,3,12,5,0,10,4,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step309392 : Forces 13 101 13 [1,7,11,9,0,3,0,5,12,10,4,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step216559 : Forces 13 101 12 [1,7,11,9,0,3,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step309389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309390⟩, True.intro⟩, step309391⟩, True.intro⟩, step309392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216560 : Forces 13 101 12 [1,7,0,9,11,3,0,5,0,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step216561 : Forces 13 101 12 [1,7,0,9,0,3,11,5,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step216562 : Forces 13 101 12 [1,7,0,9,0,3,0,5,11,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step139448 : Forces 13 101 11 [1,7,0,9,0,3,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step216558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216559⟩, True.intro⟩, step216560⟩, True.intro⟩, step216561⟩, True.intro⟩, step216562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79080 : Forces 13 101 10 [1,7,0,9,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step139443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139444⟩, True.intro⟩, step139445⟩, True.intro⟩, step139446⟩, True.intro⟩, step139447⟩, step139448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139449 : Forces 13 101 11 [1,7,0,0,9,3,0,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step216563 : Forces 13 101 12 [1,7,10,0,9,3,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step216564 : Forces 13 101 12 [1,7,10,11,9,3,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(909,p 0x1964c4a0992730839439c8),(455,p 0x65325282241cc)] ?_
  decide +kernel

theorem step216565 : Forces 13 101 12 [1,7,10,0,9,3,11,5,0,0,4,2] [] Required := by
  refine priced 9999 [(256,p 0xcb26250252712930949488e41862083102),(2565,p 0x194c94a02908),(1025,p 0x4c94a02108)] ?_
  decide +kernel

theorem step381195 : Forces 13 101 14 [1,7,10,0,9,3,0,5,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step420571 : Forces 13 101 15 [1,7,10,13,9,3,0,5,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step420572 : Forces 13 101 15 [1,7,10,13,9,3,14,5,11,0,4,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step420573 : Forces 13 101 15 [1,7,10,13,9,3,0,5,11,14,4,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step381196 : Forces 13 101 14 [1,7,10,13,9,3,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step420571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420572⟩, True.intro⟩, True.intro⟩, step420573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381197 : Forces 13 101 14 [1,7,10,0,9,3,13,5,11,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step381198 : Forces 13 101 14 [1,7,10,0,9,3,0,5,11,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step309393 : Forces 13 101 13 [1,7,10,0,9,3,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step381195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381196⟩, True.intro⟩, True.intro⟩, step381197⟩, True.intro⟩, True.intro⟩, step381198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216566 : Forces 13 101 12 [1,7,10,0,9,3,0,5,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step309393
  decide +kernel

theorem step216567 : Forces 13 101 12 [1,7,10,0,9,3,0,5,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step139450 : Forces 13 101 11 [1,7,10,0,9,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216564⟩, True.intro⟩, True.intro⟩, step216565⟩, True.intro⟩, step216566⟩, step216567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216568 : Forces 13 101 12 [1,7,0,10,9,3,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step216569 : Forces 13 101 12 [1,7,11,10,9,3,0,5,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step216570 : Forces 13 101 12 [1,7,0,10,9,3,11,5,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step381199 : Forces 13 101 14 [1,7,0,10,9,3,0,5,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step381200 : Forces 13 101 14 [1,7,13,10,9,3,0,5,11,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step381201 : Forces 13 101 14 [1,7,0,10,9,3,13,5,11,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step381202 : Forces 13 101 14 [1,7,0,10,9,3,0,5,11,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step309394 : Forces 13 101 13 [1,7,0,10,9,3,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step381199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381201⟩, True.intro⟩, True.intro⟩, step381202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216571 : Forces 13 101 12 [1,7,0,10,9,3,0,5,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step309394
  decide +kernel

theorem step381203 : Forces 13 101 14 [1,7,0,10,9,3,0,5,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step420574 : Forces 13 101 15 [1,7,13,10,9,3,0,5,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step420575 : Forces 13 101 15 [1,7,13,10,9,3,14,5,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step420576 : Forces 13 101 15 [1,7,13,10,9,3,0,5,14,11,4,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step381204 : Forces 13 101 14 [1,7,13,10,9,3,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step420574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420575⟩, True.intro⟩, step420576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420577 : Forces 13 101 15 [1,7,0,10,9,3,13,5,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step420578 : Forces 13 101 15 [1,7,14,10,9,3,13,5,0,11,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step420579 : Forces 13 101 15 [1,7,0,10,9,3,13,5,14,11,4,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step381205 : Forces 13 101 14 [1,7,0,10,9,3,13,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step420577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420580 : Forces 13 101 15 [1,7,0,10,9,3,0,5,13,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step420581 : Forces 13 101 15 [1,7,14,10,9,3,0,5,13,11,4,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step420582 : Forces 13 101 15 [1,7,0,10,9,3,14,5,13,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step381206 : Forces 13 101 14 [1,7,0,10,9,3,0,5,13,11,4,2] [] Required := by
  refine splitGap ?_ step420580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309395 : Forces 13 101 13 [1,7,0,10,9,3,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step381203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381205⟩, True.intro⟩, step381206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216572 : Forces 13 101 12 [1,7,0,10,9,3,0,5,0,11,4,2] [] Required := by
  refine advance 4 6 ?_ step309395
  decide +kernel

theorem step139451 : Forces 13 101 11 [1,7,0,10,9,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216570⟩, True.intro⟩, step216571⟩, step216572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139452 : Forces 13 101 11 [1,7,0,0,9,3,10,5,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938d24318818c2)] ?_
  decide +kernel

theorem step216573 : Forces 13 101 12 [1,7,0,0,9,3,0,5,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step381207 : Forces 13 101 14 [1,7,11,0,9,3,0,5,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step420583 : Forces 13 101 15 [1,7,11,13,9,3,0,5,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step420584 : Forces 13 101 15 [1,7,11,13,9,3,14,5,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step420585 : Forces 13 101 15 [1,7,11,13,9,3,0,5,10,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step381208 : Forces 13 101 14 [1,7,11,13,9,3,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step420583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420584⟩, True.intro⟩, True.intro⟩, step420585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381209 : Forces 13 101 14 [1,7,11,0,9,3,13,5,10,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step381210 : Forces 13 101 14 [1,7,11,0,9,3,0,5,10,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step309396 : Forces 13 101 13 [1,7,11,0,9,3,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step381207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381208⟩, True.intro⟩, True.intro⟩, step381209⟩, True.intro⟩, True.intro⟩, step381210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216574 : Forces 13 101 12 [1,7,11,0,9,3,0,5,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step309396
  decide +kernel

theorem step381211 : Forces 13 101 14 [1,7,0,11,9,3,0,5,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step381212 : Forces 13 101 14 [1,7,13,11,9,3,0,5,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step381213 : Forces 13 101 14 [1,7,0,11,9,3,13,5,10,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step381214 : Forces 13 101 14 [1,7,0,11,9,3,0,5,10,13,4,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step309397 : Forces 13 101 13 [1,7,0,11,9,3,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step381211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381213⟩, True.intro⟩, True.intro⟩, step381214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216575 : Forces 13 101 12 [1,7,0,11,9,3,0,5,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step309397
  decide +kernel

theorem step381215 : Forces 13 101 14 [1,7,0,0,9,3,11,5,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step450021 : Forces 13 101 18 [1,7,13,0,9,3,11,5,10,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450022 : Forces 13 101 18 [1,7,13,17,9,3,11,5,10,0,4,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step450023 : Forces 13 101 18 [1,7,13,0,9,3,11,5,10,17,4,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step447257 : Forces 13 101 17 [1,7,13,0,9,3,11,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step450021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439482 : Forces 13 101 16 [1,7,13,0,9,3,11,5,10,0,4,2] [] Required := by
  refine advance 6 8 ?_ step447257
  decide +kernel

theorem step420586 : Forces 13 101 15 [1,7,13,0,9,3,11,5,10,0,4,2] [] Required := by
  refine advance 7 9 ?_ step439482
  decide +kernel

theorem step381216 : Forces 13 101 14 [1,7,13,0,9,3,11,5,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step420586
  decide +kernel

theorem step381217 : Forces 13 101 14 [1,7,0,13,9,3,11,5,10,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step381218 : Forces 13 101 14 [1,7,0,0,9,3,11,5,10,13,4,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step309398 : Forces 13 101 13 [1,7,0,0,9,3,11,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step381215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381216⟩, step381217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216576 : Forces 13 101 12 [1,7,0,0,9,3,11,5,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step309398
  decide +kernel

theorem step216577 : Forces 13 101 12 [1,7,0,0,9,3,0,5,10,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step139453 : Forces 13 101 11 [1,7,0,0,9,3,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step216573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216574⟩, step216575⟩, True.intro⟩, True.intro⟩, step216576⟩, True.intro⟩, True.intro⟩, step216577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216578 : Forces 13 101 12 [1,7,0,0,9,3,0,5,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step381219 : Forces 13 101 14 [1,7,11,0,9,3,0,5,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step439483 : Forces 13 101 16 [1,7,11,13,9,3,0,5,0,10,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step439484 : Forces 13 101 16 [1,7,11,13,9,3,15,5,0,10,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step439485 : Forces 13 101 16 [1,7,11,13,9,3,0,5,15,10,4,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step420587 : Forces 13 101 15 [1,7,11,13,9,3,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step439483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439484⟩, True.intro⟩, step439485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381220 : Forces 13 101 14 [1,7,11,13,9,3,0,5,0,10,4,2] [] Required := by
  refine advance 9 11 ?_ step420587
  decide +kernel

theorem step381221 : Forces 13 101 14 [1,7,11,0,9,3,13,5,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step381222 : Forces 13 101 14 [1,7,11,0,9,3,0,5,13,10,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step309399 : Forces 13 101 13 [1,7,11,0,9,3,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step381219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381220⟩, True.intro⟩, True.intro⟩, step381221⟩, True.intro⟩, step381222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216579 : Forces 13 101 12 [1,7,11,0,9,3,0,5,0,10,4,2] [] Required := by
  refine advance 4 6 ?_ step309399
  decide +kernel

theorem step381223 : Forces 13 101 14 [1,7,0,11,9,3,0,5,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step381224 : Forces 13 101 14 [1,7,13,11,9,3,0,5,0,10,4,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step381225 : Forces 13 101 14 [1,7,0,11,9,3,13,5,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step381226 : Forces 13 101 14 [1,7,0,11,9,3,0,5,13,10,4,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step309400 : Forces 13 101 13 [1,7,0,11,9,3,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step381223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381225⟩, True.intro⟩, step381226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216580 : Forces 13 101 12 [1,7,0,11,9,3,0,5,0,10,4,2] [] Required := by
  refine advance 4 6 ?_ step309400
  decide +kernel

theorem step216581 : Forces 13 101 12 [1,7,0,0,9,3,11,5,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step216582 : Forces 13 101 12 [1,7,0,0,9,3,0,5,11,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step139454 : Forces 13 101 11 [1,7,0,0,9,3,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step216578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216579⟩, step216580⟩, True.intro⟩, True.intro⟩, step216581⟩, True.intro⟩, step216582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79081 : Forces 13 101 10 [1,7,0,0,9,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step139449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139450⟩, step139451⟩, True.intro⟩, True.intro⟩, step139452⟩, True.intro⟩, step139453⟩, step139454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139455 : Forces 13 101 11 [1,7,0,0,0,3,9,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step139456 : Forces 13 101 11 [1,7,10,0,0,3,9,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step216583 : Forces 13 101 12 [1,7,0,10,0,3,9,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step216584 : Forces 13 101 12 [1,7,11,10,0,3,9,5,0,0,4,2] [] Required := by
  refine priced 2 [(1,p 0x174c94a0314a)] ?_
  decide +kernel

theorem step216585 : Forces 13 101 12 [1,7,0,10,11,3,9,5,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step381227 : Forces 13 101 14 [1,7,0,10,0,3,9,5,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step439486 : Forces 13 101 16 [1,7,13,10,0,3,9,5,11,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step439487 : Forces 13 101 16 [1,7,13,10,15,3,9,5,11,0,4,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step439488 : Forces 13 101 16 [1,7,13,10,0,3,9,5,11,15,4,2] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step420588 : Forces 13 101 15 [1,7,13,10,0,3,9,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step439486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381228 : Forces 13 101 14 [1,7,13,10,0,3,9,5,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step420588
  decide +kernel

theorem step381229 : Forces 13 101 14 [1,7,0,10,13,3,9,5,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step381230 : Forces 13 101 14 [1,7,0,10,0,3,9,5,11,13,4,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step309401 : Forces 13 101 13 [1,7,0,10,0,3,9,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step381227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381228⟩, True.intro⟩, step381229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216586 : Forces 13 101 12 [1,7,0,10,0,3,9,5,11,0,4,2] [] Required := by
  refine advance 5 7 ?_ step309401
  decide +kernel

theorem step216587 : Forces 13 101 12 [1,7,0,10,0,3,9,5,0,11,4,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step139457 : Forces 13 101 11 [1,7,0,10,0,3,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216584⟩, True.intro⟩, step216585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216586⟩, step216587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139458 : Forces 13 101 11 [1,7,0,0,10,3,9,5,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938d24318818c2)] ?_
  decide +kernel

theorem step216588 : Forces 13 101 12 [1,7,0,0,0,3,9,5,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step216589 : Forces 13 101 12 [1,7,11,0,0,3,9,5,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629229481e68841842082102),(2,p 0x294a1a2108)] ?_
  decide +kernel

theorem step381231 : Forces 13 101 14 [1,7,0,11,0,3,9,5,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381232 : Forces 13 101 14 [1,7,13,11,0,3,9,5,10,0,4,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step381233 : Forces 13 101 14 [1,7,0,11,13,3,9,5,10,0,4,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step381234 : Forces 13 101 14 [1,7,0,11,0,3,9,5,10,13,4,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step309402 : Forces 13 101 13 [1,7,0,11,0,3,9,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step381231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381232⟩, True.intro⟩, step381233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216590 : Forces 13 101 12 [1,7,0,11,0,3,9,5,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step309402
  decide +kernel

theorem step216591 : Forces 13 101 12 [1,7,0,0,11,3,9,5,10,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step216592 : Forces 13 101 12 [1,7,0,0,0,3,9,5,10,11,4,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step139459 : Forces 13 101 11 [1,7,0,0,0,3,9,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step216588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216589⟩, step216590⟩, step216591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139460 : Forces 13 101 11 [1,7,0,0,0,3,9,5,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step79082 : Forces 13 101 10 [1,7,0,0,0,3,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step139455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139456⟩, step139457⟩, step139458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139459⟩, step139460⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
