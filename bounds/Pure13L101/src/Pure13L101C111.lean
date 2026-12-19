import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10781 : Forces 13 101 8 [1,2,0,0,6,5,0,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f2c518828c2),(1,p 0x196594d320e60e728d24418820c2),(1,p 0xcb29a688e730b1c318818c2)] ?_
  decide +kernel

theorem step10782 : Forces 13 101 8 [1,2,7,0,6,5,0,0,0,0,0,4] [] Required := by
  refine priced 5001 [(194,p 0xcb2cb2a92730839468c41862083102),(243,p 0xcb2cae990730839468c41862082902),(97,p 0x32baa89e39cc),(631,p 0x32aa689e39cc),(97,p 0xcaa9a239ce)] ?_
  decide +kernel

theorem step10783 : Forces 13 101 8 [1,2,0,7,6,5,0,0,0,0,0,4] [] Required := by
  refine priced 9997 [(833,p 0xcb2cb2a92730839441c834618830c2),(834,p 0x195494a439ce)] ?_
  decide +kernel

theorem step10784 : Forces 13 101 8 [1,2,0,0,6,5,7,0,0,0,0,4] [] Required := by
  refine priced 10005 [(417,p 0xcb2cb25a0e29061282913c718838c2),(416,p 0x32caa990838d1c318818c2),(834,p 0x32caa990838b1c318818c2),(416,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step23425 : Forces 13 101 9 [1,2,0,0,6,5,0,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23426 : Forces 13 101 9 [1,2,8,0,6,5,0,7,0,0,0,4] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step23427 : Forces 13 101 9 [1,2,0,8,6,5,0,7,0,0,0,4] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step23428 : Forces 13 101 9 [1,2,0,0,6,5,8,7,0,0,0,4] [] Required := by
  refine priced 10002 [(152,p 0x65964c4a0624e312616929344818840c2),(101,p 0x65964c4a0624e2d2614929344818840c2),(151,p 0x65964c4a0624e2d2614929334618830c2),(1212,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step23429 : Forces 13 101 9 [1,2,0,0,6,5,0,7,8,0,0,4] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step52386 : Forces 13 101 10 [1,2,0,0,6,5,0,7,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step52387 : Forces 13 101 10 [1,2,9,0,6,5,0,7,0,8,0,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step52388 : Forces 13 101 10 [1,2,0,9,6,5,0,7,0,8,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step52389 : Forces 13 101 10 [1,2,0,0,6,5,9,7,0,8,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step52390 : Forces 13 101 10 [1,2,0,0,6,5,0,7,9,8,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step103374 : Forces 13 101 11 [1,2,0,0,6,5,0,7,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103375 : Forces 13 101 11 [1,2,10,0,6,5,0,7,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103376 : Forces 13 101 11 [1,2,0,10,6,5,0,7,0,8,9,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step103377 : Forces 13 101 11 [1,2,0,0,6,5,10,7,0,8,9,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103378 : Forces 13 101 11 [1,2,0,0,6,5,0,7,10,8,9,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52391 : Forces 13 101 10 [1,2,0,0,6,5,0,7,0,8,9,4] [] Required := by
  refine splitGap ?_ step103374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103375⟩, step103376⟩, True.intro⟩, True.intro⟩, step103377⟩, True.intro⟩, step103378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23430 : Forces 13 101 9 [1,2,0,0,6,5,0,7,0,8,0,4] [] Required := by
  refine splitGap ?_ step52386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52387⟩, step52388⟩, True.intro⟩, True.intro⟩, step52389⟩, True.intro⟩, step52390⟩, True.intro⟩, step52391⟩, True.intro⟩
  decide +kernel

theorem step52392 : Forces 13 101 10 [1,2,0,0,6,5,0,7,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step52393 : Forces 13 101 10 [1,2,9,0,6,5,0,7,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52394 : Forces 13 101 10 [1,2,0,9,6,5,0,7,0,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step52395 : Forces 13 101 10 [1,2,0,0,6,5,9,7,0,0,8,4] [] Required := by
  refine priced 10007 [(385,p 0x1964c4a0624e2d2614929344718838c2),(128,p 0x657292812938d1c318818c2),(1154,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step103379 : Forces 13 101 11 [1,2,0,0,6,5,0,7,9,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step103380 : Forces 13 101 11 [1,2,10,0,6,5,0,7,9,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103381 : Forces 13 101 11 [1,2,0,10,6,5,0,7,9,0,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step103382 : Forces 13 101 11 [1,2,0,0,6,5,10,7,9,0,8,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step350418 : Forces 13 101 14 [1,2,0,0,6,5,0,7,9,10,8,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step350419 : Forces 13 101 14 [1,2,13,0,6,5,0,7,9,10,8,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step350420 : Forces 13 101 14 [1,2,0,13,6,5,0,7,9,10,8,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step350421 : Forces 13 101 14 [1,2,0,0,6,5,13,7,9,10,8,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step256814 : Forces 13 101 13 [1,2,0,0,6,5,0,7,9,10,8,4] [] Required := by
  refine splitGap ?_ step350418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350419⟩, step350420⟩, True.intro⟩, True.intro⟩, step350421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169253 : Forces 13 101 12 [1,2,0,0,6,5,0,7,9,10,8,4] [] Required := by
  refine advance 10 12 ?_ step256814
  decide +kernel

theorem step103383 : Forces 13 101 11 [1,2,0,0,6,5,0,7,9,10,8,4] [] Required := by
  refine advance 4 6 ?_ step169253
  decide +kernel

theorem step52396 : Forces 13 101 10 [1,2,0,0,6,5,0,7,9,0,8,4] [] Required := by
  refine splitGap ?_ step103379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103380⟩, step103381⟩, True.intro⟩, True.intro⟩, step103382⟩, True.intro⟩, True.intro⟩, step103383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103384 : Forces 13 101 11 [1,2,0,0,6,5,0,7,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103385 : Forces 13 101 11 [1,2,10,0,6,5,0,7,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103386 : Forces 13 101 11 [1,2,0,10,6,5,0,7,0,9,8,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step103387 : Forces 13 101 11 [1,2,0,0,6,5,10,7,0,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103388 : Forces 13 101 11 [1,2,0,0,6,5,0,7,10,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52397 : Forces 13 101 10 [1,2,0,0,6,5,0,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step103384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103385⟩, step103386⟩, True.intro⟩, True.intro⟩, step103387⟩, True.intro⟩, step103388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23431 : Forces 13 101 9 [1,2,0,0,6,5,0,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step52392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52393⟩, step52394⟩, True.intro⟩, True.intro⟩, step52395⟩, True.intro⟩, step52396⟩, step52397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10785 : Forces 13 101 8 [1,2,0,0,6,5,0,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step23425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23426⟩, step23427⟩, True.intro⟩, True.intro⟩, step23428⟩, True.intro⟩, step23429⟩, step23430⟩, step23431⟩, True.intro⟩
  decide +kernel

theorem step23432 : Forces 13 101 9 [1,2,0,0,6,5,0,0,7,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step23433 : Forces 13 101 9 [1,2,8,0,6,5,0,0,7,0,0,4] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step23434 : Forces 13 101 9 [1,2,0,8,6,5,0,0,7,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0x659314932a92730939441c834618830c2),(222,p 0x65931492a990730739439c82c518828c2),(444,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step52398 : Forces 13 101 10 [1,2,0,0,6,5,8,0,7,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step52399 : Forces 13 101 10 [1,2,9,0,6,5,8,0,7,0,0,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step52400 : Forces 13 101 10 [1,2,0,9,6,5,8,0,7,0,0,4] [] Required := by
  refine priced 10001 [(435,p 0x1964c524c9483894184a0a34618828c2),(217,p 0xcb2629254941c4a0c2c518820c2),(218,p 0xcb2629254941c4a0c24418820c2),(434,p 0x6593149264a0e24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step52401 : Forces 13 101 10 [1,2,0,0,6,5,8,9,7,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step52402 : Forces 13 101 10 [1,2,0,0,6,5,8,0,7,9,0,4] [] Required := by
  refine priced 9998 [(533,p 0x3262d4316932520e290612828f34618830c2),(667,p 0xc98b50b5a4990838d1c318818c2),(267,p 0xc98b50b5a4990838b1c318818c2),(266,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step52403 : Forces 13 101 10 [1,2,0,0,6,5,8,0,7,0,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23435 : Forces 13 101 9 [1,2,0,0,6,5,8,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step52398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52399⟩, step52400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52401⟩, True.intro⟩, step52402⟩, step52403⟩, True.intro⟩
  decide +kernel

theorem step23436 : Forces 13 101 9 [1,2,0,0,6,5,0,8,7,0,0,4] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step52404 : Forces 13 101 10 [1,2,0,0,6,5,0,0,7,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step52405 : Forces 13 101 10 [1,2,9,0,6,5,0,0,7,8,0,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step52406 : Forces 13 101 10 [1,2,0,9,6,5,0,0,7,8,0,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step52407 : Forces 13 101 10 [1,2,0,0,6,5,9,0,7,8,0,4] [] Required := by
  refine priced 9998 [(533,p 0x3262d4316932520e290612828f34618830c2),(667,p 0xc98b50b5a4990838d1c318818c2),(267,p 0xc98b50b5a4990838b1c318818c2),(266,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step52408 : Forces 13 101 10 [1,2,0,0,6,5,0,9,7,8,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step103389 : Forces 13 101 11 [1,2,0,0,6,5,0,0,7,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step103390 : Forces 13 101 11 [1,2,10,0,6,5,0,0,7,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103391 : Forces 13 101 11 [1,2,0,10,6,5,0,0,7,8,9,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step103392 : Forces 13 101 11 [1,2,0,0,6,5,10,0,7,8,9,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103393 : Forces 13 101 11 [1,2,0,0,6,5,0,10,7,8,9,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52409 : Forces 13 101 10 [1,2,0,0,6,5,0,0,7,8,9,4] [] Required := by
  refine splitGap ?_ step103389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103390⟩, step103391⟩, True.intro⟩, True.intro⟩, step103392⟩, step103393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23437 : Forces 13 101 9 [1,2,0,0,6,5,0,0,7,8,0,4] [] Required := by
  refine splitGap ?_ step52404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52405⟩, step52406⟩, True.intro⟩, True.intro⟩, step52407⟩, step52408⟩, True.intro⟩, True.intro⟩, step52409⟩, True.intro⟩
  decide +kernel

theorem step52410 : Forces 13 101 10 [1,2,0,0,6,5,0,0,7,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step52411 : Forces 13 101 10 [1,2,9,0,6,5,0,0,7,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52412 : Forces 13 101 10 [1,2,0,9,6,5,0,0,7,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0x19314932992730839439c834618830c2),(1667,p 0x294a2239ce),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step103394 : Forces 13 101 11 [1,2,0,0,6,5,9,0,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step103395 : Forces 13 101 11 [1,2,10,0,6,5,9,0,7,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103396 : Forces 13 101 11 [1,2,0,10,6,5,9,0,7,0,8,4] [] Required := by
  refine priced 10003 [(667,p 0xc98a4992907128309414420834618830c2),(222,p 0x32629254941c420c2c518828c2),(1778,p 0x5294)] ?_
  decide +kernel

theorem step103397 : Forces 13 101 11 [1,2,0,0,6,5,9,10,7,0,8,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step103398 : Forces 13 101 11 [1,2,0,0,6,5,9,0,7,10,8,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step52413 : Forces 13 101 10 [1,2,0,0,6,5,9,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step103394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103395⟩, step103396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103397⟩, True.intro⟩, step103398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103399 : Forces 13 101 11 [1,2,0,0,6,5,0,9,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step103400 : Forces 13 101 11 [1,2,10,0,6,5,0,9,7,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103401 : Forces 13 101 11 [1,2,0,10,6,5,0,9,7,0,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step103402 : Forces 13 101 11 [1,2,0,0,6,5,10,9,7,0,8,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step350422 : Forces 13 101 14 [1,2,0,0,6,5,0,9,7,10,8,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step350423 : Forces 13 101 14 [1,2,13,0,6,5,0,9,7,10,8,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step350424 : Forces 13 101 14 [1,2,0,13,6,5,0,9,7,10,8,4] [] Required := by
  refine priced 125 [(8,p 0xa94730939441c834618830c2),(2,p 0x990730839439c834618830c2),(1,p 0x44839839ca24418818c2)] ?_
  decide +kernel

theorem step350425 : Forces 13 101 14 [1,2,0,0,6,5,13,9,7,10,8,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step256815 : Forces 13 101 13 [1,2,0,0,6,5,0,9,7,10,8,4] [] Required := by
  refine splitGap ?_ step350422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350423⟩, step350424⟩, True.intro⟩, True.intro⟩, step350425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169254 : Forces 13 101 12 [1,2,0,0,6,5,0,9,7,10,8,4] [] Required := by
  refine advance 10 12 ?_ step256815
  decide +kernel

theorem step103403 : Forces 13 101 11 [1,2,0,0,6,5,0,9,7,10,8,4] [] Required := by
  refine advance 4 6 ?_ step169254
  decide +kernel

theorem step52414 : Forces 13 101 10 [1,2,0,0,6,5,0,9,7,0,8,4] [] Required := by
  refine splitGap ?_ step103399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103400⟩, step103401⟩, True.intro⟩, True.intro⟩, step103402⟩, True.intro⟩, True.intro⟩, step103403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103404 : Forces 13 101 11 [1,2,0,0,6,5,0,0,7,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step103405 : Forces 13 101 11 [1,2,10,0,6,5,0,0,7,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103406 : Forces 13 101 11 [1,2,0,10,6,5,0,0,7,9,8,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step103407 : Forces 13 101 11 [1,2,0,0,6,5,10,0,7,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103408 : Forces 13 101 11 [1,2,0,0,6,5,0,10,7,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52415 : Forces 13 101 10 [1,2,0,0,6,5,0,0,7,9,8,4] [] Required := by
  refine splitGap ?_ step103404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103405⟩, step103406⟩, True.intro⟩, True.intro⟩, step103407⟩, step103408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23438 : Forces 13 101 9 [1,2,0,0,6,5,0,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step52410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52411⟩, step52412⟩, True.intro⟩, True.intro⟩, step52413⟩, step52414⟩, True.intro⟩, step52415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10786 : Forces 13 101 8 [1,2,0,0,6,5,0,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step23432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23433⟩, step23434⟩, True.intro⟩, True.intro⟩, step23435⟩, step23436⟩, True.intro⟩, step23437⟩, step23438⟩, True.intro⟩
  decide +kernel

theorem step23439 : Forces 13 101 9 [1,2,0,0,6,5,0,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step23440 : Forces 13 101 9 [1,2,8,0,6,5,0,0,0,7,0,4] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step23441 : Forces 13 101 9 [1,2,0,8,6,5,0,0,0,7,0,4] [] Required := by
  refine priced 9997 [(833,p 0x64c5a8caea92730839439c834618830c2),(1667,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step23442 : Forces 13 101 9 [1,2,0,0,6,5,8,0,0,7,0,4] [] Required := by
  refine priced 9999 [(370,p 0x64c5a8cb2620e29061482913c718838c2),(371,p 0x19316a2e990838d1c318818c2),(370,p 0x19316a2a990838d1c318818c2),(741,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step52416 : Forces 13 101 10 [1,2,0,0,6,5,0,8,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step52417 : Forces 13 101 10 [1,2,9,0,6,5,0,8,0,7,0,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step52418 : Forces 13 101 10 [1,2,0,9,6,5,0,8,0,7,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step52419 : Forces 13 101 10 [1,2,0,0,6,5,9,8,0,7,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step52420 : Forces 13 101 10 [1,2,0,0,6,5,0,8,9,7,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step103409 : Forces 13 101 11 [1,2,0,0,6,5,0,8,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103410 : Forces 13 101 11 [1,2,10,0,6,5,0,8,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103411 : Forces 13 101 11 [1,2,0,10,6,5,0,8,0,7,9,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step103412 : Forces 13 101 11 [1,2,0,0,6,5,10,8,0,7,9,4] [] Required := by
  refine priced 10006 [(556,p 0x3262502d2714931134618830c2),(833,p 0xa92940b1c318818c2),(278,p 0x12948b1c318818c2)] ?_
  decide +kernel

theorem step256816 : Forces 13 101 13 [1,2,0,0,6,5,0,8,10,7,9,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step256817 : Forces 13 101 13 [1,2,12,0,6,5,0,8,10,7,9,4] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step256818 : Forces 13 101 13 [1,2,0,12,6,5,0,8,10,7,9,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step256819 : Forces 13 101 13 [1,2,0,0,6,5,12,8,10,7,9,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step169255 : Forces 13 101 12 [1,2,0,0,6,5,0,8,10,7,9,4] [] Required := by
  refine splitGap ?_ step256816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256817⟩, step256818⟩, True.intro⟩, True.intro⟩, step256819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103413 : Forces 13 101 11 [1,2,0,0,6,5,0,8,10,7,9,4] [] Required := by
  refine advance 4 6 ?_ step169255
  decide +kernel

theorem step52421 : Forces 13 101 10 [1,2,0,0,6,5,0,8,0,7,9,4] [] Required := by
  refine splitGap ?_ step103409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103410⟩, step103411⟩, True.intro⟩, True.intro⟩, step103412⟩, True.intro⟩, step103413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23443 : Forces 13 101 9 [1,2,0,0,6,5,0,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step52416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52417⟩, step52418⟩, True.intro⟩, True.intro⟩, step52419⟩, True.intro⟩, step52420⟩, True.intro⟩, step52421⟩, True.intro⟩
  decide +kernel

theorem step52422 : Forces 13 101 10 [1,2,0,0,6,5,0,0,8,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step52423 : Forces 13 101 10 [1,2,9,0,6,5,0,0,8,7,0,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step52424 : Forces 13 101 10 [1,2,0,9,6,5,0,0,8,7,0,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step52425 : Forces 13 101 10 [1,2,0,0,6,5,9,0,8,7,0,4] [] Required := by
  refine priced 9998 [(533,p 0x3262d4316932520e290612828f34618830c2),(667,p 0xc98b50b5a4990838d1c318818c2),(267,p 0xc98b50b5a4990838b1c318818c2),(266,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step52426 : Forces 13 101 10 [1,2,0,0,6,5,0,9,8,7,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step103414 : Forces 13 101 11 [1,2,0,0,6,5,0,0,8,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step103415 : Forces 13 101 11 [1,2,10,0,6,5,0,0,8,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103416 : Forces 13 101 11 [1,2,0,10,6,5,0,0,8,7,9,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step103417 : Forces 13 101 11 [1,2,0,0,6,5,10,0,8,7,9,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step103418 : Forces 13 101 11 [1,2,0,0,6,5,0,10,8,7,9,4] [] Required := by
  refine priced 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step52427 : Forces 13 101 10 [1,2,0,0,6,5,0,0,8,7,9,4] [] Required := by
  refine splitGap ?_ step103414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103415⟩, step103416⟩, True.intro⟩, True.intro⟩, step103417⟩, step103418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23444 : Forces 13 101 9 [1,2,0,0,6,5,0,0,8,7,0,4] [] Required := by
  refine splitGap ?_ step52422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52423⟩, step52424⟩, True.intro⟩, True.intro⟩, step52425⟩, step52426⟩, True.intro⟩, True.intro⟩, step52427⟩, True.intro⟩
  decide +kernel

theorem step52428 : Forces 13 101 10 [1,2,0,0,6,5,0,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step52429 : Forces 13 101 10 [1,2,9,0,6,5,0,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52430 : Forces 13 101 10 [1,2,0,9,6,5,0,0,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step52431 : Forces 13 101 10 [1,2,0,0,6,5,9,0,0,7,8,4] [] Required := by
  refine priced 9 [(1,p 0x5d3210710830d1c318818c2),(1,p 0x2a990838d1c318818c2),(1,p 0x2a890838d1c318818c2)] ?_
  decide +kernel

theorem step103419 : Forces 13 101 11 [1,2,0,0,6,5,0,9,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103420 : Forces 13 101 11 [1,2,10,0,6,5,0,9,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103421 : Forces 13 101 11 [1,2,0,10,6,5,0,9,0,7,8,4] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a92730839441c834618830c2),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step103422 : Forces 13 101 11 [1,2,0,0,6,5,10,9,0,7,8,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step103423 : Forces 13 101 11 [1,2,0,0,6,5,0,9,10,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step52432 : Forces 13 101 10 [1,2,0,0,6,5,0,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step103419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103420⟩, step103421⟩, True.intro⟩, True.intro⟩, step103422⟩, True.intro⟩, step103423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52433 : Forces 13 101 10 [1,2,0,0,6,5,0,0,9,7,8,4] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step23445 : Forces 13 101 9 [1,2,0,0,6,5,0,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step52428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52429⟩, step52430⟩, True.intro⟩, True.intro⟩, step52431⟩, step52432⟩, step52433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10787 : Forces 13 101 8 [1,2,0,0,6,5,0,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step23439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23440⟩, step23441⟩, True.intro⟩, True.intro⟩, step23442⟩, step23443⟩, step23444⟩, True.intro⟩, step23445⟩, True.intro⟩
  decide +kernel

theorem step10788 : Forces 13 101 8 [1,2,0,0,6,5,0,0,0,0,7,4] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step4314 : Forces 13 101 7 [1,2,0,0,6,5,0,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step10781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10782⟩, step10783⟩, True.intro⟩, True.intro⟩, step10784⟩, step10785⟩, step10786⟩, step10787⟩, step10788⟩, True.intro⟩
  decide +kernel

end Pure13L101
