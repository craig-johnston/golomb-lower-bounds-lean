import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32888 : Forces 13 101 9 [1,3,7,0,0,6,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step32889 : Forces 13 101 9 [1,3,7,8,0,6,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x65964c4a0a9473111ca40c51862883142),(357,p 0xcb2a94941320e61a2948),(1429,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step70506 : Forces 13 101 10 [1,3,7,0,8,6,0,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step70507 : Forces 13 101 10 [1,3,7,9,8,6,0,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839439c8),(1,p 0x32cb24a504c839839ca),(1,p 0x1965325282239cc)] ?_
  decide +kernel

theorem step70508 : Forces 13 101 10 [1,3,7,0,8,6,9,5,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step70509 : Forces 13 101 10 [1,3,7,0,8,6,0,5,9,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step293314 : Forces 13 101 13 [1,3,7,0,8,6,0,5,0,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step293315 : Forces 13 101 13 [1,3,7,12,8,6,0,5,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step293316 : Forces 13 101 13 [1,3,7,0,8,6,12,5,0,9,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a326250292714930949478c41862083102),(2777,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step293317 : Forces 13 101 13 [1,3,7,0,8,6,0,5,12,9,0,2] [] Required := by
  refine priced 9998 [(323,p 0x19316a18b48c5a0a94730939478c41862083102),(483,p 0x19316a18b48c5a0a92730839468c41862083102),(1775,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step293318 : Forces 13 101 13 [1,3,7,0,8,6,0,5,0,9,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step202748 : Forces 13 101 12 [1,3,7,0,8,6,0,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step293314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step293315⟩, True.intro⟩, True.intro⟩, step293316⟩, True.intro⟩, step293317⟩, True.intro⟩, step293318⟩, True.intro⟩
  decide +kernel

theorem step128210 : Forces 13 101 11 [1,3,7,0,8,6,0,5,0,9,0,2] [] Required := by
  refine advance 0 3 ?_ step202748
  decide +kernel

theorem step70510 : Forces 13 101 10 [1,3,7,0,8,6,0,5,0,9,0,2] [] Required := by
  refine advance 1 3 ?_ step128210
  decide +kernel

theorem step70511 : Forces 13 101 10 [1,3,7,0,8,6,0,5,0,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32890 : Forces 13 101 9 [1,3,7,0,8,6,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step70506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70507⟩, True.intro⟩, True.intro⟩, step70508⟩, True.intro⟩, step70509⟩, step70510⟩, step70511⟩, True.intro⟩
  decide +kernel

theorem step32891 : Forces 13 101 9 [1,3,7,0,0,6,8,5,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x32caa525025272258841842082102),(1,p 0x6554c94a06922106),(1,p 0x6552529162108),(1,p 0x5294)] ?_
  decide +kernel

theorem step70512 : Forces 13 101 10 [1,3,7,0,0,6,0,5,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step70513 : Forces 13 101 10 [1,3,7,9,0,6,0,5,8,0,0,2] [] Required := by
  refine priced 10003 [(278,p 0x32c98a48c520992731118a40c51862883142),(1111,p 0x659294914a41320e61a3148),(278,p 0x32a94a4911ce61a2948),(1389,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step70514 : Forces 13 101 10 [1,3,7,0,9,6,0,5,8,0,0,2] [] Required := by
  refine priced 40 [(3,p 0x32c98a48c520a92730939478c41862083102),(1,p 0xc94a50739c2108),(6,p 0x64a52839ce),(1,p 0x325294)] ?_
  decide +kernel

theorem step70515 : Forces 13 101 10 [1,3,7,0,0,6,9,5,8,0,0,2] [] Required := by
  refine priced 10001 [(714,p 0x1964c524529029472258841842082102),(1072,p 0x65729491e58841842082102),(1071,p 0x19294a1a2108)] ?_
  decide +kernel

theorem step70516 : Forces 13 101 10 [1,3,7,0,0,6,0,5,8,9,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step70517 : Forces 13 101 10 [1,3,7,0,0,6,0,5,8,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32892 : Forces 13 101 9 [1,3,7,0,0,6,0,5,8,0,0,2] [] Required := by
  refine splitGap ?_ step70512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70513⟩, step70514⟩, True.intro⟩, step70515⟩, True.intro⟩, True.intro⟩, step70516⟩, step70517⟩, True.intro⟩
  decide +kernel

theorem step70518 : Forces 13 101 10 [1,3,7,0,0,6,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step70519 : Forces 13 101 10 [1,3,7,9,0,6,0,5,0,8,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step293319 : Forces 13 101 13 [1,3,7,0,9,6,0,5,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step293320 : Forces 13 101 13 [1,3,7,12,9,6,0,5,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step371672 : Forces 13 101 14 [1,3,7,0,9,6,12,5,0,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step371673 : Forces 13 101 14 [1,3,7,13,9,6,12,5,0,8,0,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step371674 : Forces 13 101 14 [1,3,7,0,9,6,12,5,13,8,0,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step371675 : Forces 13 101 14 [1,3,7,0,9,6,12,5,0,8,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step293321 : Forces 13 101 13 [1,3,7,0,9,6,12,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step371672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371674⟩, True.intro⟩, step371675⟩, True.intro⟩
  decide +kernel

theorem step371676 : Forces 13 101 14 [1,3,7,0,9,6,0,5,12,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step371677 : Forces 13 101 14 [1,3,7,13,9,6,0,5,12,8,0,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step371678 : Forces 13 101 14 [1,3,7,0,9,6,13,5,12,8,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a18b48c5a078c41862083102),(2777,p 0xc5ac2108)] ?_
  decide +kernel

theorem step371679 : Forces 13 101 14 [1,3,7,0,9,6,0,5,12,8,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step293322 : Forces 13 101 13 [1,3,7,0,9,6,0,5,12,8,0,2] [] Required := by
  refine splitGap ?_ step371676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371677⟩, True.intro⟩, True.intro⟩, step371678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371679⟩, True.intro⟩
  decide +kernel

theorem step371680 : Forces 13 101 14 [1,3,7,0,9,6,0,5,0,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step371681 : Forces 13 101 14 [1,3,7,13,9,6,0,5,0,8,12,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step446075 : Forces 13 101 17 [1,3,7,0,9,6,13,5,0,8,12,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step449677 : Forces 13 101 18 [1,3,7,16,9,6,13,5,0,8,12,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449678 : Forces 13 101 18 [1,3,7,16,9,6,13,5,17,8,12,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step446076 : Forces 13 101 17 [1,3,7,16,9,6,13,5,0,8,12,2] [] Required := by
  refine splitGap ?_ step449677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446077 : Forces 13 101 17 [1,3,7,0,9,6,13,5,16,8,12,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step436915 : Forces 13 101 16 [1,3,7,0,9,6,13,5,0,8,12,2] [] Required := by
  refine splitGap ?_ step446075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415391 : Forces 13 101 15 [1,3,7,0,9,6,13,5,0,8,12,2] [] Required := by
  refine advance 4 6 ?_ step436915
  decide +kernel

theorem step371682 : Forces 13 101 14 [1,3,7,0,9,6,13,5,0,8,12,2] [] Required := by
  refine advance 10 12 ?_ step415391
  decide +kernel

theorem step446078 : Forces 13 101 17 [1,3,7,0,9,6,0,5,13,8,12,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446079 : Forces 13 101 17 [1,3,7,16,9,6,0,5,13,8,12,2] [] Required := by
  refine collision 1 5 8 12 35 ?_
  decide +kernel

theorem step446080 : Forces 13 101 17 [1,3,7,0,9,6,16,5,13,8,12,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step436916 : Forces 13 101 16 [1,3,7,0,9,6,0,5,13,8,12,2] [] Required := by
  refine splitGap ?_ step446078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446079⟩, True.intro⟩, True.intro⟩, step446080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415392 : Forces 13 101 15 [1,3,7,0,9,6,0,5,13,8,12,2] [] Required := by
  refine advance 4 6 ?_ step436916
  decide +kernel

theorem step371683 : Forces 13 101 14 [1,3,7,0,9,6,0,5,13,8,12,2] [] Required := by
  refine advance 10 12 ?_ step415392
  decide +kernel

theorem step293323 : Forces 13 101 13 [1,3,7,0,9,6,0,5,0,8,12,2] [] Required := by
  refine splitGap ?_ step371680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371681⟩, True.intro⟩, True.intro⟩, step371682⟩, True.intro⟩, step371683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202749 : Forces 13 101 12 [1,3,7,0,9,6,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step293319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step293320⟩, True.intro⟩, True.intro⟩, step293321⟩, True.intro⟩, step293322⟩, True.intro⟩, step293323⟩, True.intro⟩
  decide +kernel

theorem step128211 : Forces 13 101 11 [1,3,7,0,9,6,0,5,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step202749
  decide +kernel

theorem step70520 : Forces 13 101 10 [1,3,7,0,9,6,0,5,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step128211
  decide +kernel

theorem step70521 : Forces 13 101 10 [1,3,7,0,0,6,9,5,0,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025272258841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281e2108)] ?_
  decide +kernel

theorem step70522 : Forces 13 101 10 [1,3,7,0,0,6,0,5,9,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step70523 : Forces 13 101 10 [1,3,7,0,0,6,0,5,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32893 : Forces 13 101 9 [1,3,7,0,0,6,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step70518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70519⟩, step70520⟩, True.intro⟩, step70521⟩, True.intro⟩, step70522⟩, True.intro⟩, step70523⟩, True.intro⟩
  decide +kernel

theorem step32894 : Forces 13 101 9 [1,3,7,0,0,6,0,5,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14596 : Forces 13 101 8 [1,3,7,0,0,6,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32889⟩, step32890⟩, True.intro⟩, step32891⟩, True.intro⟩, step32892⟩, step32893⟩, step32894⟩, True.intro⟩
  decide +kernel

theorem step32895 : Forces 13 101 9 [1,3,0,7,0,6,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step32896 : Forces 13 101 9 [1,3,8,7,0,6,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x65964c4a0a9473111ca40c51862883142),(357,p 0xcb2a94941320e61a2948),(1429,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step32897 : Forces 13 101 9 [1,3,0,7,8,6,0,5,0,0,0,2] [] Required := by
  refine priced 9997 [(417,p 0x65964c4a0a94730939441c834618830c2),(416,p 0x65964c4a0a92730839441c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step70524 : Forces 13 101 10 [1,3,0,7,0,6,8,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step70525 : Forces 13 101 10 [1,3,9,7,0,6,8,5,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step70526 : Forces 13 101 10 [1,3,0,7,9,6,8,5,0,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x19659312814938a4984a4a3c618830c2)] ?_
  decide +kernel

theorem step70527 : Forces 13 101 10 [1,3,0,7,0,6,8,5,9,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step128212 : Forces 13 101 11 [1,3,0,7,0,6,8,5,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128213 : Forces 13 101 11 [1,3,10,7,0,6,8,5,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step128214 : Forces 13 101 11 [1,3,0,7,10,6,8,5,0,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step128215 : Forces 13 101 11 [1,3,0,7,0,6,8,5,10,9,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step128216 : Forces 13 101 11 [1,3,0,7,0,6,8,5,0,9,10,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step70528 : Forces 13 101 10 [1,3,0,7,0,6,8,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step128212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128213⟩, True.intro⟩, step128214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128215⟩, True.intro⟩, step128216⟩, True.intro⟩
  decide +kernel

theorem step128217 : Forces 13 101 11 [1,3,0,7,0,6,8,5,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step128218 : Forces 13 101 11 [1,3,10,7,0,6,8,5,0,0,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step128219 : Forces 13 101 11 [1,3,0,7,10,6,8,5,0,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0x65931281493894984a4a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step293324 : Forces 13 101 13 [1,3,0,7,0,6,8,5,10,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293325 : Forces 13 101 13 [1,3,12,7,0,6,8,5,10,0,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293326 : Forces 13 101 13 [1,3,0,7,12,6,8,5,10,0,9,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step293327 : Forces 13 101 13 [1,3,0,7,0,6,8,5,10,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step202750 : Forces 13 101 12 [1,3,0,7,0,6,8,5,10,0,9,2] [] Required := by
  refine splitGap ?_ step293324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293325⟩, True.intro⟩, step293326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128220 : Forces 13 101 11 [1,3,0,7,0,6,8,5,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step202750
  decide +kernel

theorem step128221 : Forces 13 101 11 [1,3,0,7,0,6,8,5,0,10,9,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step70529 : Forces 13 101 10 [1,3,0,7,0,6,8,5,0,0,9,2] [] Required := by
  refine splitGap ?_ step128217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128218⟩, True.intro⟩, step128219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128220⟩, step128221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32898 : Forces 13 101 9 [1,3,0,7,0,6,8,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step70524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70525⟩, True.intro⟩, step70526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70527⟩, step70528⟩, step70529⟩, True.intro⟩
  decide +kernel

theorem step70530 : Forces 13 101 10 [1,3,0,7,0,6,0,5,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step70531 : Forces 13 101 10 [1,3,9,7,0,6,0,5,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step70532 : Forces 13 101 10 [1,3,0,7,9,6,0,5,8,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step70533 : Forces 13 101 10 [1,3,0,7,0,6,9,5,8,0,0,2] [] Required := by
  refine priced 10003 [(469,p 0x32c98a48c520628e294626414834618830c2),(52,p 0x1964c524629029471e314824418820c2),(677,p 0xcb2529229481a314824418820c2)] ?_
  decide +kernel

theorem step128222 : Forces 13 101 11 [1,3,0,7,0,6,0,5,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step128223 : Forces 13 101 11 [1,3,10,7,0,6,0,5,8,9,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step128224 : Forces 13 101 11 [1,3,0,7,10,6,0,5,8,9,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step128225 : Forces 13 101 11 [1,3,0,7,0,6,10,5,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step202751 : Forces 13 101 12 [1,3,0,7,0,6,0,5,8,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202752 : Forces 13 101 12 [1,3,11,7,0,6,0,5,8,9,10,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step202753 : Forces 13 101 12 [1,3,0,7,11,6,0,5,8,9,10,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step202754 : Forces 13 101 12 [1,3,0,7,0,6,11,5,8,9,10,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step128226 : Forces 13 101 11 [1,3,0,7,0,6,0,5,8,9,10,2] [] Required := by
  refine splitGap ?_ step202751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202752⟩, True.intro⟩, step202753⟩, True.intro⟩, step202754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70534 : Forces 13 101 10 [1,3,0,7,0,6,0,5,8,9,0,2] [] Required := by
  refine splitGap ?_ step128222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128223⟩, True.intro⟩, step128224⟩, True.intro⟩, step128225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128226⟩, True.intro⟩
  decide +kernel

theorem step128227 : Forces 13 101 11 [1,3,0,7,0,6,0,5,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step128228 : Forces 13 101 11 [1,3,10,7,0,6,0,5,8,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step128229 : Forces 13 101 11 [1,3,0,7,10,6,0,5,8,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step293328 : Forces 13 101 13 [1,3,0,7,0,6,10,5,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293329 : Forces 13 101 13 [1,3,12,7,0,6,10,5,8,0,9,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step293330 : Forces 13 101 13 [1,3,0,7,12,6,10,5,8,0,9,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step293331 : Forces 13 101 13 [1,3,0,7,0,6,10,5,8,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step202755 : Forces 13 101 12 [1,3,0,7,0,6,10,5,8,0,9,2] [] Required := by
  refine splitGap ?_ step293328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293329⟩, True.intro⟩, step293330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128230 : Forces 13 101 11 [1,3,0,7,0,6,10,5,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step202755
  decide +kernel

theorem step293332 : Forces 13 101 13 [1,3,0,7,0,6,0,5,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step293333 : Forces 13 101 13 [1,3,12,7,0,6,0,5,8,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step293334 : Forces 13 101 13 [1,3,0,7,12,6,0,5,8,10,9,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step293335 : Forces 13 101 13 [1,3,0,7,0,6,12,5,8,10,9,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step202756 : Forces 13 101 12 [1,3,0,7,0,6,0,5,8,10,9,2] [] Required := by
  refine splitGap ?_ step293332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293333⟩, True.intro⟩, step293334⟩, True.intro⟩, step293335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128231 : Forces 13 101 11 [1,3,0,7,0,6,0,5,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step202756
  decide +kernel

theorem step70535 : Forces 13 101 10 [1,3,0,7,0,6,0,5,8,0,9,2] [] Required := by
  refine splitGap ?_ step128227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128228⟩, True.intro⟩, step128229⟩, True.intro⟩, step128230⟩, True.intro⟩, True.intro⟩, step128231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32899 : Forces 13 101 9 [1,3,0,7,0,6,0,5,8,0,0,2] [] Required := by
  refine splitGap ?_ step70530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70531⟩, True.intro⟩, step70532⟩, True.intro⟩, step70533⟩, True.intro⟩, True.intro⟩, step70534⟩, step70535⟩, True.intro⟩
  decide +kernel

theorem step70536 : Forces 13 101 10 [1,3,0,7,0,6,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step70537 : Forces 13 101 10 [1,3,9,7,0,6,0,5,0,8,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step70538 : Forces 13 101 10 [1,3,0,7,9,6,0,5,0,8,0,2] [] Required := by
  refine priced 9997 [(417,p 0x3262d464c4a0a94730939441c834618830c2),(416,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step128232 : Forces 13 101 11 [1,3,0,7,0,6,9,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128233 : Forces 13 101 11 [1,3,10,7,0,6,9,5,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step128234 : Forces 13 101 11 [1,3,0,7,10,6,9,5,0,8,0,2] [] Required := by
  refine priced 33 [(2,p 0x64c5a8c98940a49c4a4c34618830c2),(1,p 0x64c5a8c98940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step128235 : Forces 13 101 11 [1,3,0,7,0,6,9,5,10,8,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step128236 : Forces 13 101 11 [1,3,0,7,0,6,9,5,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step70539 : Forces 13 101 10 [1,3,0,7,0,6,9,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step128232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128233⟩, True.intro⟩, step128234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128235⟩, True.intro⟩, step128236⟩, True.intro⟩
  decide +kernel

theorem step128237 : Forces 13 101 11 [1,3,0,7,0,6,0,5,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step128238 : Forces 13 101 11 [1,3,10,7,0,6,0,5,9,8,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step128239 : Forces 13 101 11 [1,3,0,7,10,6,0,5,9,8,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step128240 : Forces 13 101 11 [1,3,0,7,0,6,10,5,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step202757 : Forces 13 101 12 [1,3,0,7,0,6,0,5,9,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202758 : Forces 13 101 12 [1,3,11,7,0,6,0,5,9,8,10,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step202759 : Forces 13 101 12 [1,3,0,7,11,6,0,5,9,8,10,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step202760 : Forces 13 101 12 [1,3,0,7,0,6,11,5,9,8,10,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step128241 : Forces 13 101 11 [1,3,0,7,0,6,0,5,9,8,10,2] [] Required := by
  refine splitGap ?_ step202757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202758⟩, True.intro⟩, step202759⟩, True.intro⟩, step202760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70540 : Forces 13 101 10 [1,3,0,7,0,6,0,5,9,8,0,2] [] Required := by
  refine splitGap ?_ step128237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128238⟩, True.intro⟩, step128239⟩, True.intro⟩, step128240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128241⟩, True.intro⟩
  decide +kernel

theorem step128242 : Forces 13 101 11 [1,3,0,7,0,6,0,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step128243 : Forces 13 101 11 [1,3,10,7,0,6,0,5,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step128244 : Forces 13 101 11 [1,3,0,7,10,6,0,5,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step293336 : Forces 13 101 13 [1,3,0,7,0,6,10,5,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step293337 : Forces 13 101 13 [1,3,12,7,0,6,10,5,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step293338 : Forces 13 101 13 [1,3,0,7,12,6,10,5,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step293339 : Forces 13 101 13 [1,3,0,7,0,6,10,5,12,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202761 : Forces 13 101 12 [1,3,0,7,0,6,10,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step293336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293337⟩, True.intro⟩, step293338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128245 : Forces 13 101 11 [1,3,0,7,0,6,10,5,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step202761
  decide +kernel

theorem step293340 : Forces 13 101 13 [1,3,0,7,0,6,0,5,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step293341 : Forces 13 101 13 [1,3,12,7,0,6,0,5,10,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step293342 : Forces 13 101 13 [1,3,0,7,12,6,0,5,10,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step293343 : Forces 13 101 13 [1,3,0,7,0,6,12,5,10,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step202762 : Forces 13 101 12 [1,3,0,7,0,6,0,5,10,8,9,2] [] Required := by
  refine splitGap ?_ step293340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293341⟩, True.intro⟩, step293342⟩, True.intro⟩, step293343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128246 : Forces 13 101 11 [1,3,0,7,0,6,0,5,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step202762
  decide +kernel

theorem step70541 : Forces 13 101 10 [1,3,0,7,0,6,0,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step128242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128243⟩, True.intro⟩, step128244⟩, True.intro⟩, step128245⟩, True.intro⟩, step128246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32900 : Forces 13 101 9 [1,3,0,7,0,6,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step70536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70537⟩, True.intro⟩, step70538⟩, True.intro⟩, step70539⟩, True.intro⟩, step70540⟩, True.intro⟩, step70541⟩, True.intro⟩
  decide +kernel

theorem step70542 : Forces 13 101 10 [1,3,0,7,0,6,0,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step70543 : Forces 13 101 10 [1,3,9,7,0,6,0,5,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step202763 : Forces 13 101 12 [1,3,0,7,9,6,0,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step202764 : Forces 13 101 12 [1,3,11,7,9,6,0,5,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step202765 : Forces 13 101 12 [1,3,0,7,9,6,11,5,0,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step202766 : Forces 13 101 12 [1,3,0,7,9,6,0,5,11,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step293344 : Forces 13 101 13 [1,3,0,7,9,6,0,5,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293345 : Forces 13 101 13 [1,3,12,7,9,6,0,5,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step371684 : Forces 13 101 14 [1,3,0,7,9,6,12,5,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step371685 : Forces 13 101 14 [1,3,13,7,9,6,12,5,0,11,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step371686 : Forces 13 101 14 [1,3,0,7,9,6,12,5,13,11,8,2] [] Required := by
  refine collision 3 7 8 12 34 ?_
  decide +kernel

theorem step293346 : Forces 13 101 13 [1,3,0,7,9,6,12,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step371684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371687 : Forces 13 101 14 [1,3,0,7,9,6,0,5,12,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step371688 : Forces 13 101 14 [1,3,13,7,9,6,0,5,12,11,8,2] [] Required := by
  refine collision 0 5 8 12 33 ?_
  decide +kernel

theorem step371689 : Forces 13 101 14 [1,3,0,7,9,6,13,5,12,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step293347 : Forces 13 101 13 [1,3,0,7,9,6,0,5,12,11,8,2] [] Required := by
  refine splitGap ?_ step371687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202767 : Forces 13 101 12 [1,3,0,7,9,6,0,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step293344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293346⟩, True.intro⟩, step293347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128247 : Forces 13 101 11 [1,3,0,7,9,6,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step202763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202765⟩, True.intro⟩, step202766⟩, step202767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70544 : Forces 13 101 10 [1,3,0,7,9,6,0,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128247
  decide +kernel

theorem step202768 : Forces 13 101 12 [1,3,0,7,0,6,9,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step202769 : Forces 13 101 12 [1,3,11,7,0,6,9,5,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step293348 : Forces 13 101 13 [1,3,0,7,11,6,9,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293349 : Forces 13 101 13 [1,3,12,7,11,6,9,5,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step293350 : Forces 13 101 13 [1,3,0,7,11,6,9,5,12,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step293351 : Forces 13 101 13 [1,3,0,7,11,6,9,5,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step202770 : Forces 13 101 12 [1,3,0,7,11,6,9,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step293348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293350⟩, step293351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293352 : Forces 13 101 13 [1,3,0,7,0,6,9,5,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293353 : Forces 13 101 13 [1,3,12,7,0,6,9,5,11,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step293354 : Forces 13 101 13 [1,3,0,7,12,6,9,5,11,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step293355 : Forces 13 101 13 [1,3,0,7,0,6,9,5,11,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step202771 : Forces 13 101 12 [1,3,0,7,0,6,9,5,11,0,8,2] [] Required := by
  refine splitGap ?_ step293352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293353⟩, True.intro⟩, step293354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293356 : Forces 13 101 13 [1,3,0,7,0,6,9,5,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step293357 : Forces 13 101 13 [1,3,12,7,0,6,9,5,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step293358 : Forces 13 101 13 [1,3,0,7,12,6,9,5,0,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step371690 : Forces 13 101 14 [1,3,0,7,0,6,9,5,12,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step371691 : Forces 13 101 14 [1,3,13,7,0,6,9,5,12,11,8,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step371692 : Forces 13 101 14 [1,3,0,7,13,6,9,5,12,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step293359 : Forces 13 101 13 [1,3,0,7,0,6,9,5,12,11,8,2] [] Required := by
  refine splitGap ?_ step371690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371691⟩, True.intro⟩, step371692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202772 : Forces 13 101 12 [1,3,0,7,0,6,9,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step293356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293357⟩, True.intro⟩, step293358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128248 : Forces 13 101 11 [1,3,0,7,0,6,9,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step202768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202769⟩, True.intro⟩, step202770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202771⟩, step202772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70545 : Forces 13 101 10 [1,3,0,7,0,6,9,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128248
  decide +kernel

theorem step202773 : Forces 13 101 12 [1,3,0,7,0,6,0,5,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202774 : Forces 13 101 12 [1,3,11,7,0,6,0,5,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step293360 : Forces 13 101 13 [1,3,0,7,11,6,0,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293361 : Forces 13 101 13 [1,3,12,7,11,6,0,5,9,0,8,2] [] Required := by
  refine priced 9999 [(909,p 0xc98a48c520a92730839441c8)] ?_
  decide +kernel

theorem step293362 : Forces 13 101 13 [1,3,0,7,11,6,12,5,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step371693 : Forces 13 101 14 [1,3,0,7,11,6,0,5,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step371694 : Forces 13 101 14 [1,3,13,7,11,6,0,5,9,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step371695 : Forces 13 101 14 [1,3,0,7,11,6,13,5,9,12,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step293363 : Forces 13 101 13 [1,3,0,7,11,6,0,5,9,12,8,2] [] Required := by
  refine splitGap ?_ step371693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202775 : Forces 13 101 12 [1,3,0,7,11,6,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step293360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293362⟩, True.intro⟩, True.intro⟩, step293363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293364 : Forces 13 101 13 [1,3,0,7,0,6,11,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293365 : Forces 13 101 13 [1,3,12,7,0,6,11,5,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step293366 : Forces 13 101 13 [1,3,0,7,12,6,11,5,9,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step293367 : Forces 13 101 13 [1,3,0,7,0,6,11,5,9,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step202776 : Forces 13 101 12 [1,3,0,7,0,6,11,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step293364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293365⟩, True.intro⟩, step293366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293368 : Forces 13 101 13 [1,3,0,7,0,6,0,5,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step293369 : Forces 13 101 13 [1,3,12,7,0,6,0,5,9,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step293370 : Forces 13 101 13 [1,3,0,7,12,6,0,5,9,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step293371 : Forces 13 101 13 [1,3,0,7,0,6,12,5,9,11,8,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step202777 : Forces 13 101 12 [1,3,0,7,0,6,0,5,9,11,8,2] [] Required := by
  refine splitGap ?_ step293368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293369⟩, True.intro⟩, step293370⟩, True.intro⟩, step293371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128249 : Forces 13 101 11 [1,3,0,7,0,6,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step202773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202774⟩, True.intro⟩, step202775⟩, True.intro⟩, step202776⟩, True.intro⟩, True.intro⟩, step202777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70546 : Forces 13 101 10 [1,3,0,7,0,6,0,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128249
  decide +kernel

theorem step202778 : Forces 13 101 12 [1,3,0,7,0,6,0,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202779 : Forces 13 101 12 [1,3,11,7,0,6,0,5,0,9,8,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step202780 : Forces 13 101 12 [1,3,0,7,11,6,0,5,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step202781 : Forces 13 101 12 [1,3,0,7,0,6,11,5,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step293372 : Forces 13 101 13 [1,3,0,7,0,6,0,5,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step293373 : Forces 13 101 13 [1,3,12,7,0,6,0,5,11,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step293374 : Forces 13 101 13 [1,3,0,7,12,6,0,5,11,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step293375 : Forces 13 101 13 [1,3,0,7,0,6,12,5,11,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step202782 : Forces 13 101 12 [1,3,0,7,0,6,0,5,11,9,8,2] [] Required := by
  refine splitGap ?_ step293372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293373⟩, True.intro⟩, step293374⟩, True.intro⟩, step293375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128250 : Forces 13 101 11 [1,3,0,7,0,6,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step202778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202779⟩, True.intro⟩, step202780⟩, True.intro⟩, step202781⟩, True.intro⟩, step202782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70547 : Forces 13 101 10 [1,3,0,7,0,6,0,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step128250
  decide +kernel

theorem step32901 : Forces 13 101 9 [1,3,0,7,0,6,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step70542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70543⟩, True.intro⟩, step70544⟩, True.intro⟩, step70545⟩, True.intro⟩, step70546⟩, step70547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14597 : Forces 13 101 8 [1,3,0,7,0,6,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32896⟩, True.intro⟩, step32897⟩, True.intro⟩, step32898⟩, True.intro⟩, step32899⟩, step32900⟩, step32901⟩, True.intro⟩
  decide +kernel

end Pure13L101
