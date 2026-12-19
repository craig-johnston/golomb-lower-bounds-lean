import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3327 : Forces 16 158 11 [1,3,0,0,0,0,6,0,8,9,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb50c5a4b9683954cf34618830c2),(4,p 0xfbef9ab50c5a4b94839344f34518828c2),(4,p 0xfbec96b50b5a4a9283913cb24418820c2),(2,p 0x7d92d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step7359 : Forces 16 158 12 [1,3,10,0,0,0,6,0,8,9,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41caa678c41862083102),(4,p 0x7df7cd5a862d25ca41c9a278c41852082902),(4,p 0x7df64b5a85ad254941c89e58841842082102),(2,p 0x3ec96b5884206962108)] ?_
  decide +kernel

theorem step7360 : Forces 16 158 12 [1,3,10,11,0,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 9998 [(526,p 0x3efb662d42d692a520e4cf1ca40a51852882942),(263,p 0x7df64b5a85ad254941c89e2948),(1316,p 0x7d964b5a85ad24c841c79a2948),(263,p 0x3ecae5ad421081e294a)] ?_
  decide +kernel

theorem step12915 : Forces 16 158 13 [1,3,10,0,11,0,6,0,8,9,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step12916 : Forces 16 158 13 [1,3,10,12,11,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step12917 : Forces 16 158 13 [1,3,10,0,11,12,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5884202108)] ?_
  decide +kernel

theorem step12918 : Forces 16 158 13 [1,3,10,0,11,0,6,12,8,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(413,p 0x1f7df356a18b48b5a05ace54931468a41852082902),(661,p 0xfbed98b50b5a45ad04c831468a41852082902),(83,p 0xfb25ad63c63142108),(248,p 0x3ec96b5863182108),(83,p 0x1f64b5ac318c)] ?_
  decide +kernel

theorem step12919 : Forces 16 158 13 [1,3,10,0,11,0,6,0,8,9,12,0,0,5,2] [] Required := by
  refine priced 10004 [(215,p 0x1f7cf62c7b143d8932620e5ca31488e41872083902),(291,p 0x1f7cf62c6b1431892e5a0e4c831478a41852082902),(253,p 0x1f7cd62c631431892a520e44731468a41852082902),(126,p 0x7db318b2a4a0e3c731458841842082102),(531,p 0x1f318c1084073182108)] ?_
  decide +kernel

theorem step12920 : Forces 16 158 13 [1,3,10,0,11,0,6,0,8,9,0,12,0,5,2] [] Required := by
  refine priced 10003 [(288,p 0x1f3dac3e7ad43d69325a0e54a31478e41872083902),(72,p 0x1f3dac3662d431692a520e44731468a41852082902),(431,p 0x1f3dac3262d42d692a520e44731458a41842082102),(432,p 0x1f3dac3262d42d692a4a0e3c731458841842082102),(504,p 0x318c)] ?_
  decide +kernel

theorem step12921 : Forces 16 158 13 [1,3,10,0,11,0,6,0,8,9,0,0,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step7361 : Forces 16 158 12 [1,3,10,0,11,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12916⟩, True.intro⟩, step12917⟩, True.intro⟩, step12918⟩, True.intro⟩, True.intro⟩, step12919⟩, step12920⟩, step12921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7362 : Forces 16 158 12 [1,3,10,0,0,11,6,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step7363 : Forces 16 158 12 [1,3,10,0,0,0,6,11,8,9,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step7364 : Forces 16 158 12 [1,3,10,0,0,0,6,0,8,9,11,0,0,5,2] [] Required := by
  refine priced 10001 [(248,p 0x3ef9ec58f6287b1264c41cbaa88e41872083902),(413,p 0x3ef9ec58c62863125ca41c99e68a41852082902),(331,p 0xfb663164c941c79e58841842082102),(41,p 0x3e63184c841c7962108),(372,p 0xf98c6084207962108),(248,p 0x294a)] ?_
  decide +kernel

theorem step7365 : Forces 16 158 12 [1,3,10,0,0,0,6,0,8,9,0,11,0,5,2] [] Required := by
  refine priced 10000 [(303,p 0x3e7b587cf5a87ad264b41caaa78e41872083902),(152,p 0x3e7b5864c5a85ad254a41c89e58a41842082102),(454,p 0x3e7b5864c5a85ad254941c89e58a41842082102),(152,p 0x3e7b5864c5a85ad254941c89e58841842082102),(151,p 0x3e7b5864c5a85ad254941c79e58841842082102),(152,p 0x1a294a)] ?_
  decide +kernel

theorem step7366 : Forces 16 158 12 [1,3,10,0,0,0,6,0,8,9,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5884206962108)] ?_
  decide +kernel

theorem step3328 : Forces 16 158 11 [1,3,10,0,0,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7360⟩, step7361⟩, step7362⟩, True.intro⟩, step7363⟩, True.intro⟩, True.intro⟩, step7364⟩, step7365⟩, step7366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7367 : Forces 16 158 12 [1,3,0,10,0,0,6,0,8,9,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41caa6394834618830c2),(4,p 0x7df7cd5a862d25ca41c9a2394834518828c2),(4,p 0x7df64b5a85ad254941c89e294824418820c2),(2,p 0xfb25ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step7368 : Forces 16 158 12 [1,3,11,10,0,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 9998 [(526,p 0x3efb662d42d692a520e4cf1ca40a51852882942),(263,p 0x7df64b5a85ad254941c89e2948),(1316,p 0x7d964b5a85ad24c841c79a2948),(263,p 0x3ecae5ad421081e294a)] ?_
  decide +kernel

theorem step7369 : Forces 16 158 12 [1,3,0,10,11,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 9998 [(40,p 0x3efbe7ad43969325a0e5ca31449883c718838c2),(686,p 0x3efbe6ad431692e520e4c8314398834518828c2),(201,p 0x3efb662d42d692e520e4c831439882c518828c2),(81,p 0x3efb25ad42d692a4a0e3c731439882c518828c2)] ?_
  decide +kernel

theorem step7370 : Forces 16 158 12 [1,3,0,10,0,11,6,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step7371 : Forces 16 158 12 [1,3,0,10,0,0,6,11,8,9,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step7372 : Forces 16 158 12 [1,3,0,10,0,0,6,0,8,9,11,0,0,5,2] [] Required := by
  refine priced 10002 [(286,p 0x3ef9ec58f6287b1264b41cba641483c718838c2),(143,p 0x3ef9ec58e62863125cb41caa2394834518828c2),(285,p 0x3ef9ec58d62863125cb41c99e39482c518828c2),(143,p 0x3e63184c841c79a294824418820c2),(143,p 0x3e63184c841c796294824418820c2)] ?_
  decide +kernel

theorem step7373 : Forces 16 158 12 [1,3,0,10,0,0,6,0,8,9,0,11,0,5,2] [] Required := by
  refine priced 10002 [(143,p 0x3e7b587cf5a87ad264c41ccaa49483c718838c2),(571,p 0x3e7b587cc5a862d254a41c99e39482c518828c2),(143,p 0x3e7b5864c5a85ad254941c89e31482c418820c2),(286,p 0x3e7b5864b5a85ad254941c89e294824418820c2)] ?_
  decide +kernel

theorem step12922 : Forces 16 158 13 [1,3,0,10,0,0,6,0,8,9,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step12923 : Forces 16 158 13 [1,3,12,10,0,0,6,0,8,9,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step12924 : Forces 16 158 13 [1,3,0,10,12,0,6,0,8,9,0,0,11,5,2] [] Required := by
  refine priced 61 [(1,p 0xfbe7ad43d6932620e5ca31449883c718838c2),(1,p 0xfbe6ad431692e5a0e4c8314398834518828c2),(1,p 0xfbe6ad431692e520e4c831439882c518828c2),(3,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step12925 : Forces 16 158 13 [1,3,0,10,0,12,6,0,8,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step12926 : Forces 16 158 13 [1,3,0,10,0,0,6,12,8,9,0,0,11,5,2] [] Required := by
  refine collision 6 8 12 15 18 ?_
  decide +kernel

theorem step12927 : Forces 16 158 13 [1,3,0,10,0,0,6,0,8,9,12,0,11,5,2] [] Required := by
  refine priced 9999 [(333,p 0xf9ec58f6287b1264b41cba641483c718838c2),(250,p 0xf9ec58d62863125ca41c99e39482c518828c2),(84,p 0x7cd62c63145ca41c99e39482c518828c2),(333,p 0x36631654941c79a294824418820c2)] ?_
  decide +kernel

theorem step12928 : Forces 16 158 13 [1,3,0,10,0,0,6,0,8,9,0,12,11,5,2] [] Required := by
  refine priced 10004 [(143,p 0x7cf5a862d25cb41caa6394834618830c2),(286,p 0x7cd5a862d254a41c99e39482c518828c2),(571,p 0x6cc5a85ad254a41c89e39482c418820c2),(286,p 0x6cc5a85ad254941c89e314824418820c2)] ?_
  decide +kernel

theorem step7374 : Forces 16 158 12 [1,3,0,10,0,0,6,0,8,9,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step12922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12923⟩, True.intro⟩, step12924⟩, step12925⟩, True.intro⟩, step12926⟩, True.intro⟩, True.intro⟩, step12927⟩, step12928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3329 : Forces 16 158 11 [1,3,0,10,0,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7368⟩, True.intro⟩, step7369⟩, step7370⟩, True.intro⟩, step7371⟩, True.intro⟩, True.intro⟩, step7372⟩, step7373⟩, step7374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7375 : Forces 16 158 12 [1,3,0,0,10,0,6,0,8,9,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step12929 : Forces 16 158 13 [1,3,11,0,10,0,6,0,8,9,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step12930 : Forces 16 158 13 [1,3,11,12,10,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step12931 : Forces 16 158 13 [1,3,11,0,10,12,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 9998 [(308,p 0x1f7df3d6a1ab4992d0714830a41488e41872083902),(307,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(308,p 0xfb25ad644841c2108),(462,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step12932 : Forces 16 158 13 [1,3,11,0,10,0,6,12,8,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(413,p 0x1f7df356a18b48b5a05ace54931468a41852082902),(661,p 0xfbed98b50b5a45ad04c831468a41852082902),(83,p 0xfb25ad63c63142108),(248,p 0x3ec96b5863182108),(83,p 0x1f64b5ac318c)] ?_
  decide +kernel

theorem step17823 : Forces 16 158 14 [1,3,11,0,10,0,6,0,8,9,12,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step17824 : Forces 16 158 14 [1,3,11,13,10,0,6,0,8,9,12,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b163d8a18c4972d072a498a1cc40c61863083182),(4,p 0x3ef9ec58d62863125ca41c99062873103186),(4,p 0x3ef98c595250722398a),(2,p 0xf98c608420318c)] ?_
  decide +kernel

theorem step17825 : Forces 16 158 14 [1,3,11,0,10,13,6,0,8,9,12,0,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step17826 : Forces 16 158 14 [1,3,11,0,10,0,6,13,8,9,12,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step17827 : Forces 16 158 14 [1,3,11,0,10,0,6,0,8,9,12,13,0,5,2] [] Required := by
  refine priced 9996 [(167,p 0xf9ed60f6ac7b543da932620e54a31478e41862083102),(166,p 0xf9ed60f6ac7b543da9325a0e54931478c41862083102),(500,p 0x7cf6b07b5635aa2e520e4c831478c41852082902)] ?_
  decide +kernel

theorem step17828 : Forces 16 158 14 [1,3,11,0,10,0,6,0,8,9,12,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step12933 : Forces 16 158 13 [1,3,11,0,10,0,6,0,8,9,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step17823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17824⟩, True.intro⟩, step17825⟩, True.intro⟩, step17826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17827⟩, step17828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17829 : Forces 16 158 14 [1,3,11,0,10,0,6,0,8,9,0,12,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17830 : Forces 16 158 14 [1,3,11,13,10,0,6,0,8,9,0,12,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17831 : Forces 16 158 14 [1,3,11,0,10,13,6,0,8,9,0,12,0,5,2] [] Required := by
  refine priced 100 [(5,p 0xf9ed61f3d6a1cb4992d0714830a41488e41872083902),(2,p 0x7cf6b0c96b50b5a4a92838841858841842082102),(1,p 0x3dad2e5ad44c841c2108),(4,p 0x3dad16b5884202108),(1,p 0x1ed68b5ac4210)] ?_
  decide +kernel

theorem step17832 : Forces 16 158 14 [1,3,11,0,10,0,6,13,8,9,0,12,0,5,2] [] Required := by
  refine priced 9999 [(222,p 0xf9ed61f3d6a1ab48c5a05ace54a31478c41862083102),(445,p 0x7cf6b0d98b50c5a45ad04c831468a41852082902),(444,p 0x3e7b5864c5a85ad244731458a41842082102),(222,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step17833 : Forces 16 158 14 [1,3,11,0,10,0,6,0,8,9,13,12,0,5,2] [] Required := by
  refine priced 9996 [(167,p 0xf9ed60f6ac7b543da932620e54a31478e41862083102),(166,p 0xf9ed60f6ac7b543da9325a0e54931478c41862083102),(500,p 0x7cf6b07b5635aa2e520e4c831478c41852082902)] ?_
  decide +kernel

theorem step17834 : Forces 16 158 14 [1,3,11,0,10,0,6,0,8,9,0,12,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step12934 : Forces 16 158 13 [1,3,11,0,10,0,6,0,8,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step17829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17830⟩, True.intro⟩, step17831⟩, True.intro⟩, step17832⟩, True.intro⟩, True.intro⟩, step17833⟩, True.intro⟩, step17834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12935 : Forces 16 158 13 [1,3,11,0,10,0,6,0,8,9,0,0,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step7376 : Forces 16 158 12 [1,3,11,0,10,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12930⟩, True.intro⟩, step12931⟩, True.intro⟩, step12932⟩, True.intro⟩, True.intro⟩, step12933⟩, step12934⟩, step12935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7377 : Forces 16 158 12 [1,3,0,11,10,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 9998 [(40,p 0x3efbe7ad43969325a0e5ca31449883c718838c2),(686,p 0x3efbe6ad431692e520e4c8314398834518828c2),(201,p 0x3efb662d42d692e520e4c831439882c518828c2),(81,p 0x3efb25ad42d692a4a0e3c731439882c518828c2)] ?_
  decide +kernel

theorem step7378 : Forces 16 158 12 [1,3,0,0,10,11,6,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step7379 : Forces 16 158 12 [1,3,0,0,10,0,6,11,8,9,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step7380 : Forces 16 158 12 [1,3,0,0,10,0,6,0,8,9,11,0,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x3ef9ec58f6287b1264b41cb9462913c718838c2),(3,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(5,p 0xd6b418c6)] ?_
  decide +kernel

theorem step7381 : Forces 16 158 12 [1,3,0,0,10,0,6,0,8,9,0,11,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x3e7b587cf5a87ad264b41ca9462913c718838c2),(1,p 0x3e7b587cc5a862d254a41c990628f2c518828c2),(2,p 0x3e7b5864c5a85ad254941c88e628b24418820c2),(1,p 0x3e7b5864c5a85ad254941c78e628b24418820c2)] ?_
  decide +kernel

theorem step12936 : Forces 16 158 13 [1,3,0,0,10,0,6,0,8,9,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step12937 : Forces 16 158 13 [1,3,12,0,10,0,6,0,8,9,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step12938 : Forces 16 158 13 [1,3,0,12,10,0,6,0,8,9,0,0,11,5,2] [] Required := by
  refine priced 61 [(1,p 0xfbe7ad43d6932620e5ca31449883c718838c2),(1,p 0xfbe6ad431692e5a0e4c8314398834518828c2),(1,p 0xfbe6ad431692e520e4c831439882c518828c2),(3,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step12939 : Forces 16 158 13 [1,3,0,0,10,12,6,0,8,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step12940 : Forces 16 158 13 [1,3,0,0,10,0,6,12,8,9,0,0,11,5,2] [] Required := by
  refine collision 6 8 12 15 18 ?_
  decide +kernel

theorem step17835 : Forces 16 158 14 [1,3,0,0,10,0,6,0,8,9,12,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17836 : Forces 16 158 14 [1,3,13,0,10,0,6,0,8,9,12,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step17837 : Forces 16 158 14 [1,3,0,13,10,0,6,0,8,9,12,0,11,5,2] [] Required := by
  refine priced 10000 [(171,p 0x7cf62c7b1439892e5a0e54931441883c718838c2),(427,p 0x7cf62c6b1431892e5a0e4c8314398834518828c2),(86,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(256,p 0x3e6b16318a2e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step17838 : Forces 16 158 14 [1,3,0,0,10,13,6,0,8,9,12,0,11,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step17839 : Forces 16 158 14 [1,3,0,0,10,0,6,13,8,9,12,0,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step17840 : Forces 16 158 14 [1,3,0,0,10,0,6,0,8,9,12,13,11,5,2] [] Required := by
  refine collision 8 11 11 14 29 ?_
  decide +kernel

theorem step12941 : Forces 16 158 13 [1,3,0,0,10,0,6,0,8,9,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step17835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17836⟩, step17837⟩, True.intro⟩, step17838⟩, True.intro⟩, step17839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12942 : Forces 16 158 13 [1,3,0,0,10,0,6,0,8,9,0,12,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7382 : Forces 16 158 12 [1,3,0,0,10,0,6,0,8,9,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step12936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12937⟩, step12938⟩, True.intro⟩, step12939⟩, True.intro⟩, step12940⟩, True.intro⟩, True.intro⟩, step12941⟩, step12942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3330 : Forces 16 158 11 [1,3,0,0,10,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7376⟩, step7377⟩, True.intro⟩, step7378⟩, True.intro⟩, step7379⟩, True.intro⟩, True.intro⟩, step7380⟩, step7381⟩, step7382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3331 : Forces 16 158 11 [1,3,0,0,0,10,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 99 [(2,p 0x7df7cf5a87ad264c41c5a0c5513c718838c2),(2,p 0x7df7cf5a872d25cb41c520c4cf3c718838c2),(2,p 0x7df64c5a85ad254941c420c3cd24418820c2),(4,p 0x7df64b5a85ad254941c420c3cb24418820c2),(1,p 0x1f64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step3332 : Forces 16 158 11 [1,3,0,0,0,0,6,10,8,9,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d22d6816b3954cf34618830c2),(4,p 0x3efbe6ad4316916b41344f34518828c2),(4,p 0x1f7d92d6a16b4913cb24418820c2),(2,p 0x3ec96b58d2c91c318818c2)] ?_
  decide +kernel

theorem step3333 : Forces 16 158 11 [1,3,0,0,0,0,6,0,8,9,10,0,0,5,2] [] Required := by
  refine priced 9999 [(325,p 0x7df3d8b1ec50f624c9883975513c718838c2),(325,p 0x7df3d8b1ac50c624b9683933cf2c518828c2),(163,p 0x7cc630990838f34b24418820c2),(407,p 0x1f318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3334 : Forces 16 158 11 [1,3,0,0,0,0,6,0,8,9,0,10,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x7cf6b0f9eb50f5a4c9683955513c718838c2),(1,p 0x7cf6b0f98b50c5a4a94839344f2c518828c2),(2,p 0x7cf6b0c98b50b5a4a9283913cb24418820c2),(1,p 0x7cf6b0c98b50b5a4a92838f3cb24418820c2)] ?_
  decide +kernel

theorem step3335 : Forces 16 158 11 [1,3,0,0,0,0,6,0,8,9,0,0,10,5,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step1395 : Forces 16 158 10 [1,3,0,0,0,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step3327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3328⟩, step3329⟩, step3330⟩, step3331⟩, True.intro⟩, step3332⟩, True.intro⟩, True.intro⟩, step3333⟩, step3334⟩, step3335⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
