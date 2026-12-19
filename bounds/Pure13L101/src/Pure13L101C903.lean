import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step14571 : Forces 13 101 8 [1,3,6,0,0,0,0,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a278a41852082902),(1,p 0x1965925282689e68841842082102),(1,p 0x1965325282279a2908)] ?_
  decide +kernel

theorem step14572 : Forces 13 101 8 [1,3,6,7,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0xcb2c9894154d118a40c51862882942),(171,p 0xcb2c9894134d118a40c51862882942),(251,p 0xcb2c94941344f14a40a51852882942),(164,p 0x6596494a09a278a520528c2944),(178,p 0x1965525282689e2948),(105,p 0x1965525282289a2948),(171,p 0x6595494a08a2314a),(181,p 0x6595494a089e314a),(101,p 0x6594c94a089e314a),(4,p 0x196494a489e314a),(177,p 0x195c94a489e314a),(321,p 0x18b5894a479a294a)] ?_
  decide +kernel

theorem step32776 : Forces 13 101 9 [1,3,6,0,7,0,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step32777 : Forces 13 101 9 [1,3,6,8,7,0,0,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c83143988),(1,p 0xcb2c9294134473143188),(1,p 0x6594c94a089e318a)] ?_
  decide +kernel

theorem step32778 : Forces 13 101 9 [1,3,6,0,7,8,0,5,0,0,0,2] [] Required := by
  refine priced 9998 [(526,p 0x65964c4a0a92730939478c41862083102),(263,p 0x65954a4a0990730839468a41852082902),(790,p 0x32a92948739c2108),(1579,p 0x195494a439ce),(1053,p 0x5294)] ?_
  decide +kernel

theorem step32779 : Forces 13 101 9 [1,3,6,0,7,0,8,5,0,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0x65964a4a0524e44831468a41852082902),(313,p 0x65954a4a04a4e44831458a41852082902),(312,p 0x65954a4a04a4e44831458a41842082102),(1875,p 0x195494a4318c)] ?_
  decide +kernel

theorem step32780 : Forces 13 101 9 [1,3,6,0,7,0,0,5,8,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314918a4154c831468c41852082902),(834,p 0xc94a5113463142108),(833,p 0x3252943c63182108)] ?_
  decide +kernel

theorem step202305 : Forces 13 101 12 [1,3,6,0,7,0,0,5,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step202306 : Forces 13 101 12 [1,3,6,11,7,0,0,5,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step292806 : Forces 13 101 13 [1,3,6,0,7,11,0,5,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step292807 : Forces 13 101 13 [1,3,6,12,7,11,0,5,0,8,0,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step371382 : Forces 13 101 14 [1,3,6,0,7,11,12,5,0,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step371383 : Forces 13 101 14 [1,3,6,13,7,11,12,5,0,8,0,2] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step371384 : Forces 13 101 14 [1,3,6,0,7,11,12,5,13,8,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step371385 : Forces 13 101 14 [1,3,6,0,7,11,12,5,0,8,13,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step292808 : Forces 13 101 13 [1,3,6,0,7,11,12,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step371382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371384⟩, True.intro⟩, step371385⟩, True.intro⟩
  decide +kernel

theorem step292809 : Forces 13 101 13 [1,3,6,0,7,11,0,5,12,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839468c41852082902),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step371386 : Forces 13 101 14 [1,3,6,0,7,11,0,5,0,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step371387 : Forces 13 101 14 [1,3,6,13,7,11,0,5,0,8,12,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step371388 : Forces 13 101 14 [1,3,6,0,7,11,13,5,0,8,12,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step371389 : Forces 13 101 14 [1,3,6,0,7,11,0,5,13,8,12,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step292810 : Forces 13 101 13 [1,3,6,0,7,11,0,5,0,8,12,2] [] Required := by
  refine splitGap ?_ step371386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371387⟩, True.intro⟩, True.intro⟩, step371388⟩, True.intro⟩, step371389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202307 : Forces 13 101 12 [1,3,6,0,7,11,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step292806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292807⟩, True.intro⟩, True.intro⟩, step292808⟩, True.intro⟩, step292809⟩, True.intro⟩, step292810⟩, True.intro⟩
  decide +kernel

theorem step292811 : Forces 13 101 13 [1,3,6,0,7,0,11,5,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step292812 : Forces 13 101 13 [1,3,6,12,7,0,11,5,0,8,0,2] [] Required := by
  refine priced 10000 [(411,p 0x64c5a8c98940a49c99062863103186),(222,p 0x64c5a8c98940949c99062863103186),(126,p 0x3262d464b4a04a4e4483143188),(159,p 0x19316a2e5250252722418a),(601,p 0xc98b513252822318a),(32,p 0x3262d44c94a0318c),(31,p 0x18b5894a4318c),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step371390 : Forces 13 101 14 [1,3,6,0,7,12,11,5,0,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step371391 : Forces 13 101 14 [1,3,6,13,7,12,11,5,0,8,0,2] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step415280 : Forces 13 101 15 [1,3,6,0,7,12,11,5,13,8,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step415281 : Forces 13 101 15 [1,3,6,14,7,12,11,5,13,8,0,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step415282 : Forces 13 101 15 [1,3,6,0,7,12,11,5,13,8,14,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step371392 : Forces 13 101 14 [1,3,6,0,7,12,11,5,13,8,0,2] [] Required := by
  refine splitGap ?_ step415280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415282⟩, True.intro⟩
  decide +kernel

theorem step371393 : Forces 13 101 14 [1,3,6,0,7,12,11,5,0,8,13,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step292813 : Forces 13 101 13 [1,3,6,0,7,12,11,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step371390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371392⟩, True.intro⟩, step371393⟩, True.intro⟩
  decide +kernel

theorem step292814 : Forces 13 101 13 [1,3,6,0,7,0,11,5,12,8,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a45ad04c831468a41852082902),(1,p 0xc5ac318c)] ?_
  decide +kernel

theorem step371394 : Forces 13 101 14 [1,3,6,0,7,0,11,5,0,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step371395 : Forces 13 101 14 [1,3,6,13,7,0,11,5,0,8,12,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step371396 : Forces 13 101 14 [1,3,6,0,7,13,11,5,0,8,12,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step371397 : Forces 13 101 14 [1,3,6,0,7,0,11,5,13,8,12,2] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step292815 : Forces 13 101 13 [1,3,6,0,7,0,11,5,0,8,12,2] [] Required := by
  refine splitGap ?_ step371394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371395⟩, True.intro⟩, step371396⟩, True.intro⟩, True.intro⟩, step371397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202308 : Forces 13 101 12 [1,3,6,0,7,0,11,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step292811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292812⟩, True.intro⟩, step292813⟩, True.intro⟩, True.intro⟩, step292814⟩, True.intro⟩, step292815⟩, True.intro⟩
  decide +kernel

theorem step202309 : Forces 13 101 12 [1,3,6,0,7,0,0,5,11,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b4154c831468a41852082902)] ?_
  decide +kernel

theorem step292816 : Forces 13 101 13 [1,3,6,0,7,0,0,5,0,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831478a41852082902),(1,p 0xc92941344731468841842082102),(1,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step292817 : Forces 13 101 13 [1,3,6,12,7,0,0,5,0,8,11,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step292818 : Forces 13 101 13 [1,3,6,0,7,12,0,5,0,8,11,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step415283 : Forces 13 101 15 [1,3,6,0,7,0,12,5,0,8,11,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step415284 : Forces 13 101 15 [1,3,6,14,7,0,12,5,0,8,11,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step415285 : Forces 13 101 15 [1,3,6,0,7,14,12,5,0,8,11,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step415286 : Forces 13 101 15 [1,3,6,0,7,0,12,5,14,8,11,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step371398 : Forces 13 101 14 [1,3,6,0,7,0,12,5,0,8,11,2] [] Required := by
  refine splitGap ?_ step415283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415284⟩, True.intro⟩, step415285⟩, True.intro⟩, True.intro⟩, step415286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292819 : Forces 13 101 13 [1,3,6,0,7,0,12,5,0,8,11,2] [] Required := by
  refine advance 10 12 ?_ step371398
  decide +kernel

theorem step292820 : Forces 13 101 13 [1,3,6,0,7,0,0,5,12,8,11,2] [] Required := by
  refine priced 9 [(1,p 0x1544831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step202310 : Forces 13 101 12 [1,3,6,0,7,0,0,5,0,8,11,2] [] Required := by
  refine splitGap ?_ step292816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292817⟩, True.intro⟩, step292818⟩, step292819⟩, True.intro⟩, step292820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127871 : Forces 13 101 11 [1,3,6,0,7,0,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step202305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step202306⟩, True.intro⟩, step202307⟩, step202308⟩, True.intro⟩, step202309⟩, True.intro⟩, step202310⟩, True.intro⟩
  decide +kernel

theorem step70281 : Forces 13 101 10 [1,3,6,0,7,0,0,5,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step127871
  decide +kernel

theorem step32781 : Forces 13 101 9 [1,3,6,0,7,0,0,5,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step70281
  decide +kernel

theorem step32782 : Forces 13 101 9 [1,3,6,0,7,0,0,5,0,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step14573 : Forces 13 101 8 [1,3,6,0,7,0,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32777⟩, True.intro⟩, step32778⟩, step32779⟩, True.intro⟩, step32780⟩, step32781⟩, step32782⟩, True.intro⟩
  decide +kernel

theorem step32783 : Forces 13 101 9 [1,3,6,0,0,7,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step32784 : Forces 13 101 9 [1,3,6,8,0,7,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x65964c4a0a9473111ca40c51862883142),(357,p 0xcb2a94941320e61a2948),(1429,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step32785 : Forces 13 101 9 [1,3,6,0,8,7,0,5,0,0,0,2] [] Required := by
  refine priced 9998 [(526,p 0x65964c4a0a92730939478c41862083102),(263,p 0x65954a4a0990730839468a41852082902),(790,p 0x32a92948739c2108),(1579,p 0x195494a439ce),(1053,p 0x5294)] ?_
  decide +kernel

theorem step32786 : Forces 13 101 9 [1,3,6,0,0,7,8,5,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x32caa525025272258841842082102),(1,p 0x6554c94a06922106),(1,p 0x6552529162108),(1,p 0x5294)] ?_
  decide +kernel

theorem step32787 : Forces 13 101 9 [1,3,6,0,0,7,0,5,8,0,0,2] [] Required := by
  refine priced 10000 [(116,p 0x659314918a41528e62668c41862083102),(349,p 0x659314918a41324e62268c41862083102),(814,p 0x659294914a41320e61a58841842082102),(349,p 0x32529420e71a2108),(1163,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step202311 : Forces 13 101 12 [1,3,6,0,0,7,0,5,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step202312 : Forces 13 101 12 [1,3,6,11,0,7,0,5,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0a9473111ca40c51862883142),(357,p 0x64c5a8a94941320e61a2948),(1429,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step292821 : Forces 13 101 13 [1,3,6,0,11,7,0,5,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step292822 : Forces 13 101 13 [1,3,6,12,11,7,0,5,0,8,0,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step371399 : Forces 13 101 14 [1,3,6,0,11,7,12,5,0,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step371400 : Forces 13 101 14 [1,3,6,13,11,7,12,5,0,8,0,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step371401 : Forces 13 101 14 [1,3,6,0,11,7,12,5,13,8,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step415287 : Forces 13 101 15 [1,3,6,0,11,7,12,5,0,8,13,2] [14] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step415288 : Forces 13 101 15 [1,3,6,14,11,7,12,5,0,8,13,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step415289 : Forces 13 101 15 [1,3,6,0,11,7,12,5,14,8,13,2] [] Required := by
  refine collision 4 8 8 11 35 ?_
  decide +kernel

theorem step371402 : Forces 13 101 14 [1,3,6,0,11,7,12,5,0,8,13,2] [] Required := by
  refine splitGap ?_ step415287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292823 : Forces 13 101 13 [1,3,6,0,11,7,12,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step371399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371401⟩, True.intro⟩, step371402⟩, True.intro⟩
  decide +kernel

theorem step371403 : Forces 13 101 14 [1,3,6,0,11,7,0,5,12,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step371404 : Forces 13 101 14 [1,3,6,13,11,7,0,5,12,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839439c8),(1,p 0x64c5a862d24c839839ca),(1,p 0x19316a2239cc)] ?_
  decide +kernel

theorem step371405 : Forces 13 101 14 [1,3,6,0,11,7,13,5,12,8,0,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step415290 : Forces 13 101 15 [1,3,6,0,11,7,0,5,12,8,13,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step415291 : Forces 13 101 15 [1,3,6,14,11,7,0,5,12,8,13,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step415292 : Forces 13 101 15 [1,3,6,0,11,7,14,5,12,8,13,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step371406 : Forces 13 101 14 [1,3,6,0,11,7,0,5,12,8,13,2] [] Required := by
  refine splitGap ?_ step415290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415291⟩, True.intro⟩, True.intro⟩, step415292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292824 : Forces 13 101 13 [1,3,6,0,11,7,0,5,12,8,0,2] [] Required := by
  refine splitGap ?_ step371403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371404⟩, True.intro⟩, True.intro⟩, step371405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371406⟩, True.intro⟩
  decide +kernel

theorem step371407 : Forces 13 101 14 [1,3,6,0,11,7,0,5,0,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step371408 : Forces 13 101 14 [1,3,6,13,11,7,0,5,0,8,12,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step371409 : Forces 13 101 14 [1,3,6,0,11,7,13,5,0,8,12,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step371410 : Forces 13 101 14 [1,3,6,0,11,7,0,5,13,8,12,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step292825 : Forces 13 101 13 [1,3,6,0,11,7,0,5,0,8,12,2] [] Required := by
  refine splitGap ?_ step371407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371408⟩, True.intro⟩, True.intro⟩, step371409⟩, True.intro⟩, step371410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202313 : Forces 13 101 12 [1,3,6,0,11,7,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step292821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292822⟩, True.intro⟩, True.intro⟩, step292823⟩, True.intro⟩, step292824⟩, True.intro⟩, step292825⟩, True.intro⟩
  decide +kernel

theorem step202314 : Forces 13 101 12 [1,3,6,0,0,7,11,5,0,8,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(833,p 0x3262d45494a06922106),(833,p 0x94a4294a)] ?_
  decide +kernel

theorem step202315 : Forces 13 101 12 [1,3,6,0,0,7,0,5,11,8,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51120e61a58841842082102),(833,p 0x3262d44483986922106)] ?_
  decide +kernel

theorem step202316 : Forces 13 101 12 [1,3,6,0,0,7,0,5,0,8,11,2] [] Required := by
  refine priced 10001 [(1429,p 0xa94941120e61a58841842082102),(1428,p 0x2a4a504473986922106)] ?_
  decide +kernel

theorem step127872 : Forces 13 101 11 [1,3,6,0,0,7,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step202311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step202312⟩, step202313⟩, True.intro⟩, step202314⟩, True.intro⟩, step202315⟩, True.intro⟩, step202316⟩, True.intro⟩
  decide +kernel

theorem step70282 : Forces 13 101 10 [1,3,6,0,0,7,0,5,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step127872
  decide +kernel

theorem step32788 : Forces 13 101 9 [1,3,6,0,0,7,0,5,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step70282
  decide +kernel

theorem step32789 : Forces 13 101 9 [1,3,6,0,0,7,0,5,0,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step14574 : Forces 13 101 8 [1,3,6,0,0,7,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32784⟩, step32785⟩, True.intro⟩, step32786⟩, True.intro⟩, step32787⟩, step32788⟩, step32789⟩, True.intro⟩
  decide +kernel

theorem step14575 : Forces 13 101 8 [1,3,6,0,0,0,7,5,0,0,0,2] [] Required := by
  refine priced 10000 [(217,p 0xcb2a94940949c89e58a41852082902),(1305,p 0xcb2a94940949c89e58841842082102),(217,p 0xcb2a92940949c89e58841842082102),(652,p 0x195494a47962108),(870,p 0x195494a4294a)] ?_
  decide +kernel

theorem step14576 : Forces 13 101 8 [1,3,6,0,0,0,0,5,7,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0xcb2629231482a9a268c41852082902),(417,p 0x19294a2279648841842082102),(1250,p 0x64a52879a294a)] ?_
  decide +kernel

theorem step32790 : Forces 13 101 9 [1,3,6,0,0,0,0,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step32791 : Forces 13 101 9 [1,3,6,8,0,0,0,5,0,7,0,2] [] Required := by
  refine priced 9999 [(251,p 0x64c5a8c9894154d118a40c51862882942),(171,p 0x64c5a8c9894134d118a40c51862882942),(251,p 0x64c5a8c94941344f14a40a51852882942),(164,p 0x3262d46494a09a278a520528c2944),(178,p 0xc98b51525282689e2948),(105,p 0xc98b51525282289a2948),(171,p 0x3262d45494a08a2314a),(181,p 0x3262d45494a089e314a),(101,p 0x3262d44c94a089e314a),(4,p 0xc98b5094a489e314a),(177,p 0xc96b5094a489e314a),(321,p 0x18b5894a479a294a)] ?_
  decide +kernel

theorem step202317 : Forces 13 101 12 [1,3,6,0,8,0,0,5,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step202318 : Forces 13 101 12 [1,3,6,11,8,0,0,5,0,7,0,2] [] Required := by
  refine priced 10000 [(411,p 0xc98b51931282a99062863103186),(222,p 0xc98b51931282699062863103186),(126,p 0x64c5a8c9694134483143188),(159,p 0x3262d45ca4a09a2418a),(601,p 0x3262d44c94a08a2318a),(32,p 0xc98b513252822318c),(31,p 0x62d6252922318c),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step292826 : Forces 13 101 13 [1,3,6,0,8,11,0,5,0,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step292827 : Forces 13 101 13 [1,3,6,12,8,11,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step371411 : Forces 13 101 14 [1,3,6,0,8,11,12,5,0,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step371412 : Forces 13 101 14 [1,3,6,13,8,11,12,5,0,7,0,2] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step415293 : Forces 13 101 15 [1,3,6,0,8,11,12,5,13,7,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step415294 : Forces 13 101 15 [1,3,6,14,8,11,12,5,13,7,0,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step415295 : Forces 13 101 15 [1,3,6,0,8,11,12,5,13,7,14,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step371413 : Forces 13 101 14 [1,3,6,0,8,11,12,5,13,7,0,2] [] Required := by
  refine splitGap ?_ step415293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415295⟩, True.intro⟩
  decide +kernel

theorem step415296 : Forces 13 101 15 [1,3,6,0,8,11,12,5,0,7,13,2] [14] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step415297 : Forces 13 101 15 [1,3,6,14,8,11,12,5,0,7,13,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step415298 : Forces 13 101 15 [1,3,6,0,8,11,12,5,14,7,13,2] [] Required := by
  refine collision 4 8 8 12 36 ?_
  decide +kernel

theorem step371414 : Forces 13 101 14 [1,3,6,0,8,11,12,5,0,7,13,2] [] Required := by
  refine splitGap ?_ step415296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292828 : Forces 13 101 13 [1,3,6,0,8,11,12,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step371411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371413⟩, True.intro⟩, step371414⟩, True.intro⟩
  decide +kernel

theorem step292829 : Forces 13 101 13 [1,3,6,0,8,11,0,5,12,7,0,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step292830 : Forces 13 101 13 [1,3,6,0,8,11,0,5,0,7,12,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step202319 : Forces 13 101 12 [1,3,6,0,8,11,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step292826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292827⟩, True.intro⟩, True.intro⟩, step292828⟩, True.intro⟩, step292829⟩, True.intro⟩, step292830⟩, True.intro⟩
  decide +kernel

theorem step292831 : Forces 13 101 13 [1,3,6,0,8,0,11,5,0,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step292832 : Forces 13 101 13 [1,3,6,12,8,0,11,5,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step371415 : Forces 13 101 14 [1,3,6,0,8,12,11,5,0,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step371416 : Forces 13 101 14 [1,3,6,13,8,12,11,5,0,7,0,2] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step371417 : Forces 13 101 14 [1,3,6,0,8,12,11,5,13,7,0,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step371418 : Forces 13 101 14 [1,3,6,0,8,12,11,5,0,7,13,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step292833 : Forces 13 101 13 [1,3,6,0,8,12,11,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step371415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371417⟩, True.intro⟩, step371418⟩, True.intro⟩
  decide +kernel

theorem step292834 : Forces 13 101 13 [1,3,6,0,8,0,11,5,12,7,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a45ad04c831468a41852082902),(1,p 0xc5ac318c)] ?_
  decide +kernel

theorem step371419 : Forces 13 101 14 [1,3,6,0,8,0,11,5,0,7,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step371420 : Forces 13 101 14 [1,3,6,13,8,0,11,5,0,7,12,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step371421 : Forces 13 101 14 [1,3,6,0,8,13,11,5,0,7,12,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step371422 : Forces 13 101 14 [1,3,6,0,8,0,11,5,13,7,12,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902),(3,p 0x318c)] ?_
  decide +kernel

theorem step292835 : Forces 13 101 13 [1,3,6,0,8,0,11,5,0,7,12,2] [] Required := by
  refine splitGap ?_ step371419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371420⟩, True.intro⟩, step371421⟩, True.intro⟩, True.intro⟩, step371422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202320 : Forces 13 101 12 [1,3,6,0,8,0,11,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step292831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292832⟩, True.intro⟩, step292833⟩, True.intro⟩, True.intro⟩, step292834⟩, True.intro⟩, step292835⟩, True.intro⟩
  decide +kernel

theorem step202321 : Forces 13 101 12 [1,3,6,0,8,0,0,5,11,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b4154c831468a41852082902)] ?_
  decide +kernel

theorem step202322 : Forces 13 101 12 [1,3,6,0,8,0,0,5,0,7,11,2] [] Required := by
  refine priced 5 [(1,p 0xa9494113c631458841842082102),(1,p 0x25291e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step127873 : Forces 13 101 11 [1,3,6,0,8,0,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step202317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step202318⟩, True.intro⟩, step202319⟩, step202320⟩, True.intro⟩, step202321⟩, True.intro⟩, step202322⟩, True.intro⟩
  decide +kernel

theorem step70283 : Forces 13 101 10 [1,3,6,0,8,0,0,5,0,7,0,2] [] Required := by
  refine advance 0 3 ?_ step127873
  decide +kernel

theorem step32792 : Forces 13 101 9 [1,3,6,0,8,0,0,5,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step70283
  decide +kernel

theorem step202323 : Forces 13 101 12 [1,3,6,0,0,8,0,5,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step202324 : Forces 13 101 12 [1,3,6,11,0,8,0,5,0,7,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a8a94941320e61a2948),(1,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step292836 : Forces 13 101 13 [1,3,6,0,11,8,0,5,0,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step292837 : Forces 13 101 13 [1,3,6,12,11,8,0,5,0,7,0,2] [] Required := by
  refine priced 10000 [(411,p 0x19316a32625054939841ca),(222,p 0x19316a3262504c939841ca),(126,p 0x19316a325a504c839841ca),(159,p 0x19316a2e52504c839841ca),(601,p 0xc98b51325282241cc),(32,p 0x3262d44c94a041ce),(31,p 0x18b5894a441ce),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step371423 : Forces 13 101 14 [1,3,6,0,11,8,12,5,0,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step371424 : Forces 13 101 14 [1,3,6,13,11,8,12,5,0,7,0,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step371425 : Forces 13 101 14 [1,3,6,0,11,8,12,5,13,7,0,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step371426 : Forces 13 101 14 [1,3,6,0,11,8,12,5,0,7,13,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step292838 : Forces 13 101 13 [1,3,6,0,11,8,12,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step371423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371425⟩, True.intro⟩, step371426⟩, True.intro⟩
  decide +kernel

theorem step292839 : Forces 13 101 13 [1,3,6,0,11,8,0,5,12,7,0,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step292840 : Forces 13 101 13 [1,3,6,0,11,8,0,5,0,7,12,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step202325 : Forces 13 101 12 [1,3,6,0,11,8,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step292836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292837⟩, True.intro⟩, True.intro⟩, step292838⟩, True.intro⟩, step292839⟩, True.intro⟩, step292840⟩, True.intro⟩
  decide +kernel

theorem step202326 : Forces 13 101 12 [1,3,6,0,0,8,11,5,0,7,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(833,p 0x3262d45494a06922106),(833,p 0x94a4294a)] ?_
  decide +kernel

theorem step202327 : Forces 13 101 12 [1,3,6,0,0,8,0,5,11,7,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51120e61a58841842082102),(833,p 0x3262d44483986922106)] ?_
  decide +kernel

theorem step202328 : Forces 13 101 12 [1,3,6,0,0,8,0,5,0,7,11,2] [] Required := by
  refine priced 10001 [(1429,p 0xa94941120e61a58841842082102),(1428,p 0x2a4a504473986922106)] ?_
  decide +kernel

theorem step127874 : Forces 13 101 11 [1,3,6,0,0,8,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step202323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step202324⟩, step202325⟩, True.intro⟩, step202326⟩, True.intro⟩, step202327⟩, True.intro⟩, step202328⟩, True.intro⟩
  decide +kernel

theorem step70284 : Forces 13 101 10 [1,3,6,0,0,8,0,5,0,7,0,2] [] Required := by
  refine advance 0 3 ?_ step127874
  decide +kernel

theorem step32793 : Forces 13 101 9 [1,3,6,0,0,8,0,5,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step70284
  decide +kernel

theorem step32794 : Forces 13 101 9 [1,3,6,0,0,0,8,5,0,7,0,2] [] Required := by
  refine priced 16 [(2,p 0x64c5a8a94940949c89e58841842082102),(1,p 0x64c5a8a94940949c89a58841842082102),(1,p 0x18b5894a46962108),(1,p 0x316b1a294a)] ?_
  decide +kernel

theorem step32795 : Forces 13 101 9 [1,3,6,0,0,0,0,5,8,7,0,2] [] Required := by
  refine priced 10004 [(732,p 0x64c5a862d231682aaa668a41852082902),(244,p 0x3262d431692689e68841842082102),(244,p 0x3262d42d692269a58841842082102),(731,p 0xc5ac6962108)] ?_
  decide +kernel

theorem step32796 : Forces 13 101 9 [1,3,6,0,0,0,0,5,0,7,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step14577 : Forces 13 101 8 [1,3,6,0,0,0,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step32790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32791⟩, step32792⟩, step32793⟩, step32794⟩, True.intro⟩, step32795⟩, True.intro⟩, step32796⟩, True.intro⟩
  decide +kernel

theorem step14578 : Forces 13 101 8 [1,3,6,0,0,0,0,5,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step6814 : Forces 13 101 7 [1,3,6,0,0,0,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step14571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14572⟩, step14573⟩, step14574⟩, step14575⟩, True.intro⟩, step14576⟩, step14577⟩, step14578⟩, True.intro⟩
  decide +kernel

theorem step14579 : Forces 13 101 8 [1,3,0,6,0,0,0,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step14580 : Forces 13 101 8 [1,3,7,6,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0xcb2c9894154d118a40c51862882942),(171,p 0xcb2c9894134d118a40c51862882942),(251,p 0xcb2c94941344f14a40a51852882942),(164,p 0x6596494a09a278a520528c2944),(178,p 0x1965525282689e2948),(105,p 0x1965525282289a2948),(171,p 0x6595494a08a2314a),(181,p 0x6595494a089e314a),(101,p 0x6594c94a089e314a),(4,p 0x196494a489e314a),(177,p 0x195c94a489e314a),(321,p 0x18b5894a479a294a)] ?_
  decide +kernel

end Pure13L101
