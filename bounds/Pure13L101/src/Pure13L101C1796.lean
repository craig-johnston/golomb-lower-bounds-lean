import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44829 : Forces 13 101 9 [2,1,0,0,7,0,5,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step44830 : Forces 13 101 9 [2,1,8,0,7,0,5,0,0,6,0,4] [] Required := by
  refine priced 20 [(2,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c73142908),(2,p 0x62d64c8420318c)] ?_
  decide +kernel

theorem step44831 : Forces 13 101 9 [2,1,0,8,7,0,5,0,0,6,0,4] [] Required := by
  refine priced 51 [(3,p 0x64c5a8cae520e4c831441882c518828c2),(2,p 0x64c5a8caa4a0e44731439882c518828c2),(1,p 0x64c5a8caa4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step44832 : Forces 13 101 9 [2,1,0,0,7,8,5,0,0,6,0,4] [] Required := by
  refine priced 10003 [(115,p 0x64c5a8cb2620e31061682933c718838c2),(345,p 0x64c5a8cb25a0e29061482913c718838c2),(1034,p 0x19316a2a890838b1c318818c2),(460,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step92369 : Forces 13 101 10 [2,1,0,0,7,0,5,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92370 : Forces 13 101 10 [2,1,9,0,7,0,5,8,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d45ca4a0524e44831468a41852082902),(2,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step92371 : Forces 13 101 10 [2,1,0,9,7,0,5,8,0,6,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92372 : Forces 13 101 10 [2,1,0,0,7,9,5,8,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92373 : Forces 13 101 10 [2,1,0,0,7,0,5,8,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step92374 : Forces 13 101 10 [2,1,0,0,7,0,5,8,0,6,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step44833 : Forces 13 101 9 [2,1,0,0,7,0,5,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step92369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92370⟩, step92371⟩, True.intro⟩, step92372⟩, True.intro⟩, True.intro⟩, step92373⟩, True.intro⟩, step92374⟩, True.intro⟩
  decide +kernel

theorem step44834 : Forces 13 101 9 [2,1,0,0,7,0,5,0,8,6,0,4] [] Required := by
  refine priced 10003 [(575,p 0x64c5a862d25ca41c990628f2c518828c2),(230,p 0x64c5a862d254a41c88e628f2c518828c2),(115,p 0x64c5a862d254941c78e628b24418820c2),(689,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step92375 : Forces 13 101 10 [2,1,0,0,7,0,5,0,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step92376 : Forces 13 101 10 [2,1,9,0,7,0,5,0,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step155610 : Forces 13 101 11 [2,1,0,9,7,0,5,0,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step155611 : Forces 13 101 11 [2,1,10,9,7,0,5,0,0,6,8,4] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step237382 : Forces 13 101 12 [2,1,0,9,7,10,5,0,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step237383 : Forces 13 101 12 [2,1,11,9,7,10,5,0,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step237384 : Forces 13 101 12 [2,1,0,9,7,10,5,11,0,6,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step237385 : Forces 13 101 12 [2,1,0,9,7,10,5,0,11,6,8,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step155612 : Forces 13 101 11 [2,1,0,9,7,10,5,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step237382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237384⟩, step237385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155613 : Forces 13 101 11 [2,1,0,9,7,0,5,10,0,6,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155614 : Forces 13 101 11 [2,1,0,9,7,0,5,0,10,6,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step92377 : Forces 13 101 10 [2,1,0,9,7,0,5,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step155610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155611⟩, True.intro⟩, True.intro⟩, step155612⟩, True.intro⟩, step155613⟩, step155614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92378 : Forces 13 101 10 [2,1,0,0,7,9,5,0,0,6,8,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step92379 : Forces 13 101 10 [2,1,0,0,7,0,5,9,0,6,8,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step155615 : Forces 13 101 11 [2,1,0,0,7,0,5,0,9,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step155616 : Forces 13 101 11 [2,1,10,0,7,0,5,0,9,6,8,4] [] Required := by
  refine priced 10001 [(455,p 0x2a520e44731468a41852082902),(454,p 0x26420e3c731458841842082102),(1818,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step155617 : Forces 13 101 11 [2,1,0,10,7,0,5,0,9,6,8,4] [] Required := by
  refine priced 10000 [(513,p 0x2e520e4c831439882c518828c2),(256,p 0x2a520e44731439882c518828c2),(513,p 0x2a4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step155618 : Forces 13 101 11 [2,1,0,0,7,10,5,0,9,6,8,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step155619 : Forces 13 101 11 [2,1,0,0,7,0,5,10,9,6,8,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step92380 : Forces 13 101 10 [2,1,0,0,7,0,5,0,9,6,8,4] [] Required := by
  refine splitGap ?_ step155615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155616⟩, step155617⟩, True.intro⟩, step155618⟩, True.intro⟩, step155619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44835 : Forces 13 101 9 [2,1,0,0,7,0,5,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step92375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92376⟩, step92377⟩, True.intro⟩, step92378⟩, True.intro⟩, step92379⟩, step92380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19891 : Forces 13 101 8 [2,1,0,0,7,0,5,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step44829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44830⟩, step44831⟩, True.intro⟩, step44832⟩, True.intro⟩, step44833⟩, step44834⟩, True.intro⟩, step44835⟩, True.intro⟩
  decide +kernel

theorem step44836 : Forces 13 101 9 [2,1,0,0,0,7,5,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step44837 : Forces 13 101 9 [2,1,8,0,0,7,5,0,0,6,0,4] [] Required := by
  refine priced 10002 [(65,p 0x64c5a8cb2620e2d062a88e41872083902),(194,p 0x64c5a8cb2520e29062678c41862083102),(627,p 0x64c5a8caa4a0e21061e58841842082102),(561,p 0x64c5a8aa2420e21061e58841842082102),(432,p 0x3262d455121071e2108)] ?_
  decide +kernel

theorem step92381 : Forces 13 101 10 [2,1,0,8,0,7,5,0,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step92382 : Forces 13 101 10 [2,1,9,8,0,7,5,0,0,6,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step92383 : Forces 13 101 10 [2,1,0,8,9,7,5,0,0,6,0,4] [] Required := by
  refine priced 84 [(1,p 0x3262d4659310716830a4144a083c718838c2),(3,p 0x3262d46592d0714830941442083c718838c2),(4,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step92384 : Forces 13 101 10 [2,1,0,8,0,7,5,9,0,6,0,4] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250252722394824418820c2),(834,p 0x19316a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step92385 : Forces 13 101 10 [2,1,0,8,0,7,5,0,9,6,0,4] [] Required := by
  refine priced 10005 [(213,p 0x3262d4316932620e2d062a49483c718838c2),(35,p 0x3262d43169325a0e290622394824418820c2),(1100,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step155620 : Forces 13 101 11 [2,1,0,8,0,7,5,0,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step155621 : Forces 13 101 11 [2,1,10,8,0,7,5,0,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155622 : Forces 13 101 11 [2,1,0,8,10,7,5,0,0,6,9,4] [] Required := by
  refine priced 21 [(1,p 0x659310714830941442083c718838c2),(1,p 0x194c941c420c24418820c2)] ?_
  decide +kernel

theorem step155623 : Forces 13 101 11 [2,1,0,8,0,7,5,10,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step155624 : Forces 13 101 11 [2,1,0,8,0,7,5,0,10,6,9,4] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step92386 : Forces 13 101 10 [2,1,0,8,0,7,5,0,0,6,9,4] [] Required := by
  refine splitGap ?_ step155620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155621⟩, True.intro⟩, step155622⟩, True.intro⟩, True.intro⟩, step155623⟩, step155624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44838 : Forces 13 101 9 [2,1,0,8,0,7,5,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step92381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92382⟩, True.intro⟩, step92383⟩, True.intro⟩, True.intro⟩, step92384⟩, step92385⟩, True.intro⟩, step92386⟩, True.intro⟩
  decide +kernel

theorem step44839 : Forces 13 101 9 [2,1,0,0,8,7,5,0,0,6,0,4] [] Required := by
  refine priced 10003 [(115,p 0x64c5a8cb2620e31061682933c718838c2),(345,p 0x64c5a8cb25a0e29061482913c718838c2),(1034,p 0x19316a2a890838b1c318818c2),(460,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step92387 : Forces 13 101 10 [2,1,0,0,0,7,5,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step92388 : Forces 13 101 10 [2,1,9,0,0,7,5,8,0,6,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step92389 : Forces 13 101 10 [2,1,0,9,0,7,5,8,0,6,0,4] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250252722394824418820c2),(834,p 0x19316a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step92390 : Forces 13 101 10 [2,1,0,0,9,7,5,8,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92391 : Forces 13 101 10 [2,1,0,0,0,7,5,8,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step92392 : Forces 13 101 10 [2,1,0,0,0,7,5,8,0,6,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step44840 : Forces 13 101 9 [2,1,0,0,0,7,5,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step92387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92388⟩, step92389⟩, step92390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92391⟩, True.intro⟩, step92392⟩, True.intro⟩
  decide +kernel

theorem step44841 : Forces 13 101 9 [2,1,0,0,0,7,5,0,8,6,0,4] [] Required := by
  refine priced 9998 [(175,p 0x64c5a862d264c41c5a0c5513c718838c2),(264,p 0x64c5a862d254941c4a0c3cd24418820c2),(789,p 0x64c5a862d24c941c420c3cd24418820c2),(351,p 0x3262d42d6926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step44842 : Forces 13 101 9 [2,1,0,0,0,7,5,0,0,6,8,4] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step19892 : Forces 13 101 8 [2,1,0,0,0,7,5,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step44836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44837⟩, step44838⟩, step44839⟩, True.intro⟩, True.intro⟩, step44840⟩, step44841⟩, True.intro⟩, step44842⟩, True.intro⟩
  decide +kernel

theorem step44843 : Forces 13 101 9 [2,1,0,0,0,0,5,7,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step44844 : Forces 13 101 9 [2,1,8,0,0,0,5,7,0,6,0,4] [] Required := by
  refine priced 10000 [(328,p 0x64c5a8b94940a49c89e68a41852082902),(164,p 0x64c5a8b94940a49c89e58a41852082902),(492,p 0x64c5a8b94940a49c89e58841842082102),(491,p 0x64c5a8b94940949c89e58841842082102),(164,p 0xc98b5094a479658841842082102),(1968,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step92393 : Forces 13 101 10 [2,1,0,8,0,0,5,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step92394 : Forces 13 101 10 [2,1,9,8,0,0,5,7,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step92395 : Forces 13 101 10 [2,1,0,8,9,0,5,7,0,6,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92396 : Forces 13 101 10 [2,1,0,8,0,9,5,7,0,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d464b4a0524e25262239482c518828c2),(444,p 0x19316a2e525025271e314824418820c2),(222,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step92397 : Forces 13 101 10 [2,1,0,8,0,0,5,7,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step155625 : Forces 13 101 11 [2,1,0,8,0,0,5,7,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step155626 : Forces 13 101 11 [2,1,10,8,0,0,5,7,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155627 : Forces 13 101 11 [2,1,0,8,10,0,5,7,0,6,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155628 : Forces 13 101 11 [2,1,0,8,0,10,5,7,0,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155629 : Forces 13 101 11 [2,1,0,8,0,0,5,7,10,6,9,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step92398 : Forces 13 101 10 [2,1,0,8,0,0,5,7,0,6,9,4] [] Required := by
  refine splitGap ?_ step155625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155626⟩, True.intro⟩, step155627⟩, step155628⟩, True.intro⟩, True.intro⟩, step155629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44845 : Forces 13 101 9 [2,1,0,8,0,0,5,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step92393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92394⟩, True.intro⟩, step92395⟩, step92396⟩, True.intro⟩, True.intro⟩, step92397⟩, True.intro⟩, step92398⟩, True.intro⟩
  decide +kernel

theorem step92399 : Forces 13 101 10 [2,1,0,0,8,0,5,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92400 : Forces 13 101 10 [2,1,9,0,8,0,5,7,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step92401 : Forces 13 101 10 [2,1,0,9,8,0,5,7,0,6,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92402 : Forces 13 101 10 [2,1,0,0,8,9,5,7,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92403 : Forces 13 101 10 [2,1,0,0,8,0,5,7,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step155630 : Forces 13 101 11 [2,1,0,0,8,0,5,7,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155631 : Forces 13 101 11 [2,1,10,0,8,0,5,7,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155632 : Forces 13 101 11 [2,1,0,10,8,0,5,7,0,6,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155633 : Forces 13 101 11 [2,1,0,0,8,10,5,7,0,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155634 : Forces 13 101 11 [2,1,0,0,8,0,5,7,10,6,9,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step92404 : Forces 13 101 10 [2,1,0,0,8,0,5,7,0,6,9,4] [] Required := by
  refine splitGap ?_ step155630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155631⟩, step155632⟩, True.intro⟩, step155633⟩, True.intro⟩, True.intro⟩, step155634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44846 : Forces 13 101 9 [2,1,0,0,8,0,5,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step92399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92400⟩, step92401⟩, True.intro⟩, step92402⟩, True.intro⟩, True.intro⟩, step92403⟩, True.intro⟩, step92404⟩, True.intro⟩
  decide +kernel

theorem step92405 : Forces 13 101 10 [2,1,0,0,0,8,5,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step92406 : Forces 13 101 10 [2,1,9,0,0,8,5,7,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step92407 : Forces 13 101 10 [2,1,0,9,0,8,5,7,0,6,0,4] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250252722394824418820c2),(834,p 0x19316a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step92408 : Forces 13 101 10 [2,1,0,0,9,8,5,7,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92409 : Forces 13 101 10 [2,1,0,0,0,8,5,7,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step92410 : Forces 13 101 10 [2,1,0,0,0,8,5,7,0,6,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step44847 : Forces 13 101 9 [2,1,0,0,0,8,5,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step92405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92406⟩, step92407⟩, step92408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92409⟩, True.intro⟩, step92410⟩, True.intro⟩
  decide +kernel

theorem step44848 : Forces 13 101 9 [2,1,0,0,0,0,5,7,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step44849 : Forces 13 101 9 [2,1,0,0,0,0,5,7,0,6,8,4] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step19893 : Forces 13 101 8 [2,1,0,0,0,0,5,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step44843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44844⟩, step44845⟩, step44846⟩, step44847⟩, True.intro⟩, True.intro⟩, step44848⟩, True.intro⟩, step44849⟩, True.intro⟩
  decide +kernel

theorem step19894 : Forces 13 101 8 [2,1,0,0,0,0,5,0,7,6,0,4] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a4a9283913cd24418820c2)] ?_
  decide +kernel

theorem step44850 : Forces 13 101 9 [2,1,0,0,0,0,5,0,0,6,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step44851 : Forces 13 101 9 [2,1,8,0,0,0,5,0,0,6,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step92411 : Forces 13 101 10 [2,1,0,8,0,0,5,0,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step92412 : Forces 13 101 10 [2,1,9,8,0,0,5,0,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step92413 : Forces 13 101 10 [2,1,0,8,9,0,5,0,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step155635 : Forces 13 101 11 [2,1,0,8,0,9,5,0,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step155636 : Forces 13 101 11 [2,1,10,8,0,9,5,0,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332848 : Forces 13 101 13 [2,1,0,8,10,9,5,0,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step332849 : Forces 13 101 13 [2,1,12,8,10,9,5,0,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332850 : Forces 13 101 13 [2,1,0,8,10,9,5,12,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step332851 : Forces 13 101 13 [2,1,0,8,10,9,5,0,12,6,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step237386 : Forces 13 101 12 [2,1,0,8,10,9,5,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step332848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332850⟩, step332851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155637 : Forces 13 101 11 [2,1,0,8,10,9,5,0,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237386
  decide +kernel

theorem step332852 : Forces 13 101 13 [2,1,0,8,0,9,5,10,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332853 : Forces 13 101 13 [2,1,12,8,0,9,5,10,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step448916 : Forces 13 101 17 [2,1,0,8,12,9,5,10,0,6,7,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448917 : Forces 13 101 17 [2,1,16,8,12,9,5,10,0,6,7,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step448918 : Forces 13 101 17 [2,1,0,8,12,9,5,10,16,6,7,4] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step443226 : Forces 13 101 16 [2,1,0,8,12,9,5,10,0,6,7,4] [] Required := by
  refine splitGap ?_ step448916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429021 : Forces 13 101 15 [2,1,0,8,12,9,5,10,0,6,7,4] [] Required := by
  refine advance 6 8 ?_ step443226
  decide +kernel

theorem step395838 : Forces 13 101 14 [2,1,0,8,12,9,5,10,0,6,7,4] [] Required := by
  refine advance 5 7 ?_ step429021
  decide +kernel

theorem step332854 : Forces 13 101 13 [2,1,0,8,12,9,5,10,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step395838
  decide +kernel

theorem step332855 : Forces 13 101 13 [2,1,0,8,0,9,5,10,12,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step237387 : Forces 13 101 12 [2,1,0,8,0,9,5,10,0,6,7,4] [] Required := by
  refine splitGap ?_ step332852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332853⟩, True.intro⟩, step332854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155638 : Forces 13 101 11 [2,1,0,8,0,9,5,10,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237387
  decide +kernel

theorem step155639 : Forces 13 101 11 [2,1,0,8,0,9,5,0,10,6,7,4] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step92414 : Forces 13 101 10 [2,1,0,8,0,9,5,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step155635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155636⟩, True.intro⟩, step155637⟩, True.intro⟩, True.intro⟩, step155638⟩, step155639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155640 : Forces 13 101 11 [2,1,0,8,0,0,5,9,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step155641 : Forces 13 101 11 [2,1,10,8,0,0,5,9,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332856 : Forces 13 101 13 [2,1,0,8,10,0,5,9,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step332857 : Forces 13 101 13 [2,1,12,8,10,0,5,9,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332858 : Forces 13 101 13 [2,1,0,8,10,12,5,9,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step332859 : Forces 13 101 13 [2,1,0,8,10,0,5,9,12,6,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step237388 : Forces 13 101 12 [2,1,0,8,10,0,5,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step332856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332857⟩, True.intro⟩, True.intro⟩, step332858⟩, True.intro⟩, True.intro⟩, step332859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155642 : Forces 13 101 11 [2,1,0,8,10,0,5,9,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237388
  decide +kernel

theorem step332860 : Forces 13 101 13 [2,1,0,8,0,10,5,9,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332861 : Forces 13 101 13 [2,1,12,8,0,10,5,9,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step448919 : Forces 13 101 17 [2,1,0,8,12,10,5,9,0,6,7,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448920 : Forces 13 101 17 [2,1,16,8,12,10,5,9,0,6,7,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step448921 : Forces 13 101 17 [2,1,0,8,12,10,5,9,16,6,7,4] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step443227 : Forces 13 101 16 [2,1,0,8,12,10,5,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step448919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429022 : Forces 13 101 15 [2,1,0,8,12,10,5,9,0,6,7,4] [] Required := by
  refine advance 5 7 ?_ step443227
  decide +kernel

theorem step395839 : Forces 13 101 14 [2,1,0,8,12,10,5,9,0,6,7,4] [] Required := by
  refine advance 6 8 ?_ step429022
  decide +kernel

theorem step332862 : Forces 13 101 13 [2,1,0,8,12,10,5,9,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step395839
  decide +kernel

theorem step332863 : Forces 13 101 13 [2,1,0,8,0,10,5,9,12,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step237389 : Forces 13 101 12 [2,1,0,8,0,10,5,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step332860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332861⟩, True.intro⟩, step332862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155643 : Forces 13 101 11 [2,1,0,8,0,10,5,9,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237389
  decide +kernel

theorem step155644 : Forces 13 101 11 [2,1,0,8,0,0,5,9,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step92415 : Forces 13 101 10 [2,1,0,8,0,0,5,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step155640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155641⟩, True.intro⟩, step155642⟩, step155643⟩, True.intro⟩, True.intro⟩, step155644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92416 : Forces 13 101 10 [2,1,0,8,0,0,5,0,9,6,7,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step44852 : Forces 13 101 9 [2,1,0,8,0,0,5,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step92411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92412⟩, True.intro⟩, step92413⟩, step92414⟩, True.intro⟩, step92415⟩, step92416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92417 : Forces 13 101 10 [2,1,0,0,8,0,5,0,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step92418 : Forces 13 101 10 [2,1,9,0,8,0,5,0,0,6,7,4] [] Required := by
  refine priced 9999 [(833,p 0xcaa4a0e44731458a41852082902),(1667,p 0xaa2420e3c63142908),(833,p 0x4c8420318c)] ?_
  decide +kernel

theorem step92419 : Forces 13 101 10 [2,1,0,9,8,0,5,0,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step92420 : Forces 13 101 10 [2,1,0,0,8,9,5,0,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step155645 : Forces 13 101 11 [2,1,0,0,8,0,5,9,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155646 : Forces 13 101 11 [2,1,10,0,8,0,5,9,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332864 : Forces 13 101 13 [2,1,0,10,8,0,5,9,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step332865 : Forces 13 101 13 [2,1,12,10,8,0,5,9,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332866 : Forces 13 101 13 [2,1,0,10,8,12,5,9,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step332867 : Forces 13 101 13 [2,1,0,10,8,0,5,9,12,6,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step237390 : Forces 13 101 12 [2,1,0,10,8,0,5,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step332864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332865⟩, True.intro⟩, True.intro⟩, step332866⟩, True.intro⟩, True.intro⟩, step332867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155647 : Forces 13 101 11 [2,1,0,10,8,0,5,9,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237390
  decide +kernel

theorem step155648 : Forces 13 101 11 [2,1,0,0,8,10,5,9,0,6,7,4] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step155649 : Forces 13 101 11 [2,1,0,0,8,0,5,9,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step92421 : Forces 13 101 10 [2,1,0,0,8,0,5,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step155645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155646⟩, step155647⟩, True.intro⟩, step155648⟩, True.intro⟩, True.intro⟩, step155649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155650 : Forces 13 101 11 [2,1,0,0,8,0,5,0,9,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step155651 : Forces 13 101 11 [2,1,10,0,8,0,5,0,9,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332868 : Forces 13 101 13 [2,1,0,10,8,0,5,0,9,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332869 : Forces 13 101 13 [2,1,12,10,8,0,5,0,9,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332870 : Forces 13 101 13 [2,1,0,10,8,12,5,0,9,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step332871 : Forces 13 101 13 [2,1,0,10,8,0,5,12,9,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step237391 : Forces 13 101 12 [2,1,0,10,8,0,5,0,9,6,7,4] [] Required := by
  refine splitGap ?_ step332868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332869⟩, True.intro⟩, True.intro⟩, step332870⟩, True.intro⟩, step332871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155652 : Forces 13 101 11 [2,1,0,10,8,0,5,0,9,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237391
  decide +kernel

theorem step155653 : Forces 13 101 11 [2,1,0,0,8,10,5,0,9,6,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step155654 : Forces 13 101 11 [2,1,0,0,8,0,5,10,9,6,7,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step92422 : Forces 13 101 10 [2,1,0,0,8,0,5,0,9,6,7,4] [] Required := by
  refine splitGap ?_ step155650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155651⟩, step155652⟩, True.intro⟩, step155653⟩, True.intro⟩, step155654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44853 : Forces 13 101 9 [2,1,0,0,8,0,5,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step92417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92418⟩, step92419⟩, True.intro⟩, step92420⟩, True.intro⟩, step92421⟩, step92422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44854 : Forces 13 101 9 [2,1,0,0,0,8,5,0,0,6,7,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step44855 : Forces 13 101 9 [2,1,0,0,0,0,5,8,0,6,7,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step44856 : Forces 13 101 9 [2,1,0,0,0,0,5,0,8,6,7,4] [] Required := by
  refine priced 5 [(1,p 0xa92838f3cd24418818c2)] ?_
  decide +kernel

theorem step19895 : Forces 13 101 8 [2,1,0,0,0,0,5,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step44850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44851⟩, step44852⟩, step44853⟩, step44854⟩, True.intro⟩, step44855⟩, step44856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19896 : Forces 13 101 8 [2,1,0,0,0,0,5,0,0,0,6,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19897 : Forces 13 101 8 [2,1,7,0,0,0,5,0,0,0,6,4] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

end Pure13L101
