import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4911 : Forces 16 158 11 [1,6,8,0,0,0,4,0,0,0,9,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167d95cb41caa678c41862083102),(4,p 0xfbe7b166d95ca41c9a278c41852082902),(4,p 0xfbe63165d754941c89e58841842082102),(2,p 0xf98c6154c84206962108)] ?_
  decide +kernel

theorem step4912 : Forces 16 158 11 [1,6,8,10,0,0,4,0,0,0,9,0,0,3,2] [] Required := by
  refine priced 9997 [(76,p 0x7df3d8b3ecae5a0e5511ca40c51862883142),(151,p 0x7df3d8b36cae5a0e5511ca40c51862883142),(417,p 0x7df3d8b36cae520e4d11ca40c51852882942),(151,p 0x7df3d8b32cae520e4d11ca40c51852882942),(114,p 0xfb263165d74c941c7962948),(455,p 0x3ec98c5974d121071e294a),(113,p 0xf98c6174d121071e294a)] ?_
  decide +kernel

theorem step10242 : Forces 16 158 12 [1,6,8,0,10,0,4,0,0,0,9,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3ecae5a0e54931478c41862083102),(4,p 0x7df3d8b36cae520e4c831478c41852082902),(4,p 0x7df318b2ebaa4a0e44731458841842082102),(2,p 0x1f318c2a99084063182108)] ?_
  decide +kernel

theorem step10243 : Forces 16 158 12 [1,6,8,11,10,0,4,0,0,0,9,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f6572d072a498a1cc40c61863083182),(4,p 0xfbe7b166d95ca41c99062873103186),(4,p 0x3ef98c5975d5250722398a),(2,p 0xf98c6154c8420318c)] ?_
  decide +kernel

theorem step10244 : Forces 16 158 12 [1,6,8,0,10,11,4,0,0,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step10245 : Forces 16 158 12 [1,6,8,0,10,0,4,11,0,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step16432 : Forces 16 158 13 [1,6,8,0,10,0,4,0,11,0,9,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step16433 : Forces 16 158 13 [1,6,8,12,10,0,4,0,11,0,9,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step16434 : Forces 16 158 13 [1,6,8,0,10,12,4,0,11,0,9,0,0,3,2] [] Required := by
  refine priced 40 [(2,p 0x1f7cf62cf98a4972d0714830941478e41862083102),(1,p 0x1f7cf62cc98a497290712830941478c41852082902),(1,p 0x1f318c14a5084202108),(2,p 0xe98c60a5284210)] ?_
  decide +kernel

theorem step16435 : Forces 16 158 13 [1,6,8,0,10,0,4,12,11,0,9,0,0,3,2] [] Required := by
  refine priced 10004 [(244,p 0x1f7cf62cd98a48b5205a8e4c931478c41862083102),(488,p 0x1f7cf62cc98a48b5205a8e4c831468a41852082902),(244,p 0x1f7cf62cc96a48b520528e4c831468a41852082902),(244,p 0x7cc6305a943c63142108),(243,p 0xd6b4318c)] ?_
  decide +kernel

theorem step16436 : Forces 16 158 13 [1,6,8,0,10,0,4,0,11,12,9,0,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x1f7cf62c7b1439892e5a0e54931478e41872083902),(2,p 0x1f7cf62c6b1431892e5a0e4c831478c41852082902),(1,p 0x1f7cf62c6b1431892e5a0e4c831478a41852082902),(2,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16437 : Forces 16 158 13 [1,6,8,0,10,0,4,0,11,0,9,12,0,3,2] [] Required := by
  refine priced 9997 [(86,p 0x1f3dac1ed59f3d4932620e5ca31488e41872083902),(11,p 0x1f3dac1ed59f31492e5a0e4c931478c41852082902),(706,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(11,p 0x1f3dac1ed59b31492e520e4c831468a41852082902),(70,p 0x1f3dac1ed5992d492a520e4c831458a41842082102),(129,p 0xf9ed6172949264a0e3c73142108)] ?_
  decide +kernel

theorem step16438 : Forces 16 158 13 [1,6,8,0,10,0,4,0,11,0,9,0,12,3,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step10246 : Forces 16 158 12 [1,6,8,0,10,0,4,0,11,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step16432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16433⟩, True.intro⟩, step16434⟩, True.intro⟩, step16435⟩, True.intro⟩, step16436⟩, True.intro⟩, step16437⟩, step16438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10247 : Forces 16 158 12 [1,6,8,0,10,0,4,0,0,11,9,0,0,3,2] [] Required := by
  refine priced 10003 [(206,p 0x3ef9ec58f628cae5a0e54931478e41862083102),(52,p 0x3ef9ec58f628cae5a0e4c831478c41852082902),(257,p 0x3ef9ec58d628cae5a0e4c831478c41852082902),(258,p 0x3ef9ec58d628cae520e4c831478c41852082902),(52,p 0x3ef9ec58d628cae520e4c831468a41852082902),(412,p 0x1f318c2a89083873182108)] ?_
  decide +kernel

theorem step10248 : Forces 16 158 12 [1,6,8,0,10,0,4,0,0,0,9,11,0,3,2] [] Required := by
  refine priced 10003 [(55,p 0x3e7b583dab3efb2620e5ca31488e41872083902),(792,p 0x3e7b583dab36cae520e4c831478c41852082902),(109,p 0xf9ed60d6accaea9283911cc5162106),(28,p 0x1f3dac2eaa64a0e3c73142108),(27,p 0xf9ad61755325071e398a),(109,p 0x735a55344841c398c)] ?_
  decide +kernel

theorem step10249 : Forces 16 158 12 [1,6,8,0,10,0,4,0,0,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step4913 : Forces 16 158 11 [1,6,8,0,10,0,4,0,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step10242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10243⟩, True.intro⟩, step10244⟩, True.intro⟩, step10245⟩, step10246⟩, step10247⟩, True.intro⟩, step10248⟩, step10249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4914 : Forces 16 158 11 [1,6,8,0,0,10,4,0,0,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step4915 : Forces 16 158 11 [1,6,8,0,0,0,4,10,0,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step10250 : Forces 16 158 12 [1,6,8,0,0,0,4,0,10,0,9,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step10251 : Forces 16 158 12 [1,6,8,11,0,0,4,0,10,0,9,0,0,3,2] [] Required := by
  refine priced 10001 [(783,p 0x3ef9ec59b31492e520e4d11ca40c51852882942),(142,p 0x7df318b2e5a9254941c89e2948),(143,p 0x7db318b2e5a924c941c79a2948),(71,p 0x1f318c2e5a924c941c79a2948),(142,p 0x7cc630b96a49321071e294a),(36,p 0x7cc630529421081a294a)] ?_
  decide +kernel

theorem step16439 : Forces 16 158 13 [1,6,8,0,11,0,4,0,10,0,9,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step16440 : Forces 16 158 13 [1,6,8,12,11,0,4,0,10,0,9,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step16441 : Forces 16 158 13 [1,6,8,0,11,12,4,0,10,0,9,0,0,3,2] [] Required := by
  refine priced 40 [(2,p 0x1f7cf62cf98a4972d0714830941478e41862083102),(1,p 0x1f7cf62cc98a497290712830941478c41852082902),(1,p 0x1f318c14a5084202108),(2,p 0xe98c60a5284210)] ?_
  decide +kernel

theorem step16442 : Forces 16 158 13 [1,6,8,0,11,0,4,12,10,0,9,0,0,3,2] [] Required := by
  refine priced 10004 [(244,p 0x1f7cf62cd98a48b5205a8e4c931478c41862083102),(488,p 0x1f7cf62cc98a48b5205a8e4c831468a41852082902),(244,p 0x1f7cf62cc96a48b520528e4c831468a41852082902),(244,p 0x7cc6305a943c63142108),(243,p 0xd6b4318c)] ?_
  decide +kernel

theorem step16443 : Forces 16 158 13 [1,6,8,0,11,0,4,0,10,12,9,0,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x1f7cf62c7b1439892e5a0e54931478e41872083902),(2,p 0x1f7cf62c6b1431892e5a0e4c831478c41852082902),(1,p 0x1f7cf62c6b1431892e5a0e4c831478a41852082902),(2,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16444 : Forces 16 158 13 [1,6,8,0,11,0,4,0,10,0,9,12,0,3,2] [] Required := by
  refine priced 9997 [(86,p 0x1f3dac1ed59f3d4932620e5ca31488e41872083902),(11,p 0x1f3dac1ed59f31492e5a0e4c931478c41852082902),(706,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(11,p 0x1f3dac1ed59b31492e520e4c831468a41852082902),(70,p 0x1f3dac1ed5992d492a520e4c831458a41842082102),(129,p 0xf9ed6172949264a0e3c73142108)] ?_
  decide +kernel

theorem step16445 : Forces 16 158 13 [1,6,8,0,11,0,4,0,10,0,9,0,12,3,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step10252 : Forces 16 158 12 [1,6,8,0,11,0,4,0,10,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step16439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16440⟩, True.intro⟩, step16441⟩, True.intro⟩, step16442⟩, True.intro⟩, step16443⟩, True.intro⟩, step16444⟩, step16445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10253 : Forces 16 158 12 [1,6,8,0,0,11,4,0,10,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step10254 : Forces 16 158 12 [1,6,8,0,0,0,4,11,10,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step10255 : Forces 16 158 12 [1,6,8,0,0,0,4,0,10,11,9,0,0,3,2] [] Required := by
  refine priced 10003 [(78,p 0x3ef9ec58f6287b1264c41cbaa88e41872083902),(155,p 0x3ef9ec58f6286b125cb41caa678e41872083902),(542,p 0x3ef9ec58d62863125cb41c9a278a41852082902),(155,p 0xf98c61121071e5922106),(155,p 0x3e631821081e5922106),(155,p 0xf98c6084207962108)] ?_
  decide +kernel

theorem step10256 : Forces 16 158 12 [1,6,8,0,0,0,4,0,10,0,9,11,0,3,2] [] Required := by
  refine priced 9999 [(40,p 0x3e7b583dab3e7a9264c41cbaa88e41872083902),(723,p 0x3e7b583dab3662925ca41c9a278c41852082902),(60,p 0x3e7b583dab36629254a41c9a258a41842082102),(101,p 0x3e7b583dab32629254a41c9a258a41842082102),(60,p 0x3e7b583dab32629254a41c99e58841842082102),(20,p 0x1f3dac2e5a9254941c89e58841842082102)] ?_
  decide +kernel

theorem step10257 : Forces 16 158 12 [1,6,8,0,0,0,4,0,10,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step4916 : Forces 16 158 11 [1,6,8,0,0,0,4,0,10,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step10250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10251⟩, step10252⟩, step10253⟩, True.intro⟩, step10254⟩, True.intro⟩, step10255⟩, True.intro⟩, step10256⟩, step10257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4917 : Forces 16 158 11 [1,6,8,0,0,0,4,0,0,10,9,0,0,3,2] [] Required := by
  refine priced 9997 [(132,p 0x7df3d8b1ec5195cb41caa678e41862083102),(131,p 0x7df3d8b1ec5195cb41caa278e41862083102),(132,p 0x7df3d8b1ec5195cb41caa278c41862083102),(131,p 0x7df3d8b1cc5195cb41c9a278c41852082902),(132,p 0x7df3d8b1cc5195cb41c9a278a41852082902),(131,p 0x7df3d8b18c5195cb41c9a278a41852082902),(132,p 0x3e631855121071e5922106),(263,p 0xf98c61544841c7962108)] ?_
  decide +kernel

theorem step4918 : Forces 16 158 11 [1,6,8,0,0,0,4,0,0,0,9,10,0,3,2] [] Required := by
  refine priced 10002 [(123,p 0x7cf6b07b567d95cb41caa278c41852082902),(618,p 0x7cf6b07b566d95ca41c9a278c41852082902),(123,p 0x7cf6b07b566d95ca41c9a278a41852082902),(124,p 0x7cf6b07b5665754a41c9a258841842082102)] ?_
  decide +kernel

theorem step4919 : Forces 16 158 11 [1,6,8,0,0,0,4,0,0,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step1876 : Forces 16 158 10 [1,6,8,0,0,0,4,0,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step4911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4912⟩, step4913⟩, step4914⟩, True.intro⟩, step4915⟩, step4916⟩, step4917⟩, True.intro⟩, step4918⟩, step4919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1877 : Forces 16 158 10 [1,6,8,0,0,0,4,0,0,0,0,9,0,3,2] [] Required := by
  refine priced 10005 [(104,p 0xf9ed61f7dd64c41caaa88e41872083902),(103,p 0xf9ed61f7d95cb41caa678c41852082902),(467,p 0xf9ed61f65954a41c9a278a41852082902),(51,p 0xf9ed61965754a41c89e58a41842082102),(363,p 0xf9ed6196574c941c89e58841842082102),(104,p 0x3e7b586595532507227962106)] ?_
  decide +kernel

theorem step1878 : Forces 16 158 10 [1,6,8,0,0,0,4,0,0,0,0,0,9,3,2] [] Required := by
  refine collision 1 3 12 15 14 ?_
  decide +kernel

theorem step857 : Forces 16 158 9 [1,6,0,8,0,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(60,p 0x1f7df7dd5cb41cba641483c718838c2),(87,p 0x1f7df7d95cb41cba641483c718838c2),(245,p 0x1f7df7d95cb41caa2394834518828c2),(358,p 0x1f7df65754a41c99e39482c518828c2),(77,p 0x1f7d95d754a41c89e31482c418820c2),(212,p 0x1f7d95d754941c89e294824418820c2),(27,p 0x1f6d95d74c941c796294824418820c2),(38,p 0x1f6575d544841c796294824318818c2)] ?_
  decide +kernel

theorem step1879 : Forces 16 158 10 [1,6,0,0,8,0,4,0,0,0,0,0,0,3,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df7d95cb41ca92628f34618830c2),(4,p 0x1f7df6d95ca41c990628f34518828c2),(4,p 0x1f7d95d754941c88e628b24418820c2),(2,p 0x1f65755321080c63091c318818c2)] ?_
  decide +kernel

theorem step4920 : Forces 16 158 11 [1,6,9,0,8,0,4,0,0,0,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbecae5a0e54931478c41862083102),(4,p 0xfbefb6cae520e4c831478c41852082902),(4,p 0xfbecaebaa4a0e44731458841842082102),(2,p 0xfb2baa99084063182108)] ?_
  decide +kernel

theorem step4921 : Forces 16 158 11 [1,6,9,10,8,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x7df7df6572d072a498a1cc40c61863083182),(4,p 0x1f7df6d95ca41c99062873103186),(4,p 0x7df6575d5250722398a),(2,p 0x7d95d54c8420318c)] ?_
  decide +kernel

theorem step4922 : Forces 16 158 11 [1,6,9,0,8,10,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(89,p 0x7df7df6592d0716830a41499041872083902),(514,p 0x7df7df6572d0714830941478c41862083102),(89,p 0x7df7d95d5290712830941478c41852082902),(22,p 0x3edb2aaa99283884182108),(625,p 0x7d95d54c84202108)] ?_
  decide +kernel

theorem step4923 : Forces 16 158 11 [1,6,9,0,8,0,4,10,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(196,p 0x7df7df64c4a05a4e54a31488e41862083102),(196,p 0x7df7db64b4a0524e4c831478c41852082902),(123,p 0x7df7d95cb4a0524e4c831478a41852082902),(245,p 0x7df7d95cb4a0524e4c831458a41852082902),(122,p 0x7df7595ca4a0524e4c831458a41852082902),(74,p 0x7df6d95ca4a0524e44831458a41842082102),(294,p 0x3ecaea9294873182108)] ?_
  decide +kernel

theorem step10258 : Forces 16 158 12 [1,6,9,0,8,0,4,0,10,0,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e54931478c41862083102),(4,p 0x7df7db31492e520e4c831478c41852082902),(4,p 0x7df6572d492a4a0e44731458841842082102),(2,p 0x1f657294a1084063182108)] ?_
  decide +kernel

theorem step10259 : Forces 16 158 12 [1,6,9,11,8,0,4,0,10,0,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbef98a4972d072a498a1cc40c61863083182),(4,p 0xfbefb662925ca41c99062873103186),(4,p 0x3efb2b96a495250722398a),(2,p 0xfb2b94a508420318c)] ?_
  decide +kernel

theorem step10260 : Forces 16 158 12 [1,6,9,0,8,11,4,0,10,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step10261 : Forces 16 158 12 [1,6,9,0,8,0,4,11,10,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step16446 : Forces 16 158 13 [1,6,9,0,8,0,4,0,10,11,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16447 : Forces 16 158 13 [1,6,9,12,8,0,4,0,10,11,0,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step16448 : Forces 16 158 13 [1,6,9,0,8,12,4,0,10,11,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step16449 : Forces 16 158 13 [1,6,9,0,8,0,4,12,10,11,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step19632 : Forces 16 158 14 [1,6,9,0,8,0,4,0,10,11,12,0,0,3,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step19633 : Forces 16 158 14 [1,6,9,13,8,0,4,0,10,11,12,0,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step19634 : Forces 16 158 14 [1,6,9,0,8,13,4,0,10,11,12,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step19635 : Forces 16 158 14 [1,6,9,0,8,0,4,13,10,11,12,0,0,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step19636 : Forces 16 158 14 [1,6,9,0,8,0,4,0,10,11,12,13,0,3,2] [] Required := by
  refine priced 9996 [(167,p 0xf9ed60f6ac7b543da932620e54a31478e41862083102),(166,p 0xf9ed60f6ac7b543da9325a0e54931478c41862083102),(500,p 0x7cf6b07b5635aa2e520e4c831478c41852082902)] ?_
  decide +kernel

theorem step19637 : Forces 16 158 14 [1,6,9,0,8,0,4,0,10,11,12,0,13,3,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step16450 : Forces 16 158 13 [1,6,9,0,8,0,4,0,10,11,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step19632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19633⟩, True.intro⟩, step19634⟩, True.intro⟩, step19635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19636⟩, step19637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16451 : Forces 16 158 13 [1,6,9,0,8,0,4,0,10,11,0,12,0,3,2] [] Required := by
  refine priced 9993 [(265,p 0x1f3dac3e7ad43d6932620e54a31488e41872083902),(177,p 0x1f3dac3e6ad431692a520e4c831478a41852082902),(531,p 0x1f3dac3262d42d692a4a0e44731458a41842082102),(177,p 0x3e7b5864b5a8992838f1cc5162106)] ?_
  decide +kernel

theorem step16452 : Forces 16 158 13 [1,6,9,0,8,0,4,0,10,11,0,0,12,3,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step10262 : Forces 16 158 12 [1,6,9,0,8,0,4,0,10,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16447⟩, True.intro⟩, step16448⟩, True.intro⟩, step16449⟩, True.intro⟩, True.intro⟩, step16450⟩, step16451⟩, step16452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16453 : Forces 16 158 13 [1,6,9,0,8,0,4,0,10,0,11,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step16454 : Forces 16 158 13 [1,6,9,12,8,0,4,0,10,0,11,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step16455 : Forces 16 158 13 [1,6,9,0,8,12,4,0,10,0,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step16456 : Forces 16 158 13 [1,6,9,0,8,0,4,12,10,0,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step19638 : Forces 16 158 14 [1,6,9,0,8,0,4,0,10,12,11,0,0,3,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step19639 : Forces 16 158 14 [1,6,9,13,8,0,4,0,10,12,11,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step19640 : Forces 16 158 14 [1,6,9,0,8,13,4,0,10,12,11,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0xfbe7b163d8a18c4972d0714830941478c41862083102),(370,p 0xf98c6084202108)] ?_
  decide +kernel

theorem step19641 : Forces 16 158 14 [1,6,9,0,8,0,4,13,10,12,11,0,0,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step19642 : Forces 16 158 14 [1,6,9,0,8,0,4,0,10,12,11,13,0,3,2] [] Required := by
  refine priced 9996 [(167,p 0xf9ed60f6ac7b543da932620e54a31478e41862083102),(166,p 0xf9ed60f6ac7b543da9325a0e54931478c41862083102),(500,p 0x7cf6b07b5635aa2e520e4c831478c41852082902)] ?_
  decide +kernel

theorem step19643 : Forces 16 158 14 [1,6,9,0,8,0,4,0,10,12,11,0,13,3,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step16457 : Forces 16 158 13 [1,6,9,0,8,0,4,0,10,12,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step19638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19639⟩, True.intro⟩, step19640⟩, True.intro⟩, step19641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19642⟩, step19643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16458 : Forces 16 158 13 [1,6,9,0,8,0,4,0,10,0,11,12,0,3,2] [] Required := by
  refine priced 9997 [(86,p 0x1f3dac1ed59f3d4932620e5ca31488e41872083902),(11,p 0x1f3dac1ed59f31492e5a0e4c931478c41852082902),(706,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(11,p 0x1f3dac1ed59b31492e520e4c831468a41852082902),(70,p 0x1f3dac1ed5992d492a520e4c831458a41842082102),(129,p 0xf9ed6172949264a0e3c73142108)] ?_
  decide +kernel

theorem step16459 : Forces 16 158 13 [1,6,9,0,8,0,4,0,10,0,11,0,12,3,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step10263 : Forces 16 158 12 [1,6,9,0,8,0,4,0,10,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step16453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16454⟩, True.intro⟩, step16455⟩, True.intro⟩, step16456⟩, True.intro⟩, step16457⟩, True.intro⟩, step16458⟩, step16459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10264 : Forces 16 158 12 [1,6,9,0,8,0,4,0,10,0,0,11,0,3,2] [] Required := by
  refine priced 10004 [(159,p 0x3e7b587df3d4932620e5ca31488e41872083902),(198,p 0x3e7b587d931492a520e4c831478c41852082902),(437,p 0x3e7b587d931492a520e4c831468a41852082902),(79,p 0x3e7b586592d492a4a0e44731458a41842082102),(238,p 0xf9ed6195ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step10265 : Forces 16 158 12 [1,6,9,0,8,0,4,0,10,0,0,0,11,3,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step4924 : Forces 16 158 11 [1,6,9,0,8,0,4,0,10,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10259⟩, True.intro⟩, step10260⟩, True.intro⟩, step10261⟩, True.intro⟩, step10262⟩, step10263⟩, step10264⟩, step10265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10266 : Forces 16 158 12 [1,6,9,0,8,0,4,0,0,10,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step10267 : Forces 16 158 12 [1,6,9,11,8,0,4,0,0,10,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step10268 : Forces 16 158 12 [1,6,9,0,8,11,4,0,0,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step10269 : Forces 16 158 12 [1,6,9,0,8,0,4,11,0,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step16460 : Forces 16 158 13 [1,6,9,0,8,0,4,0,11,10,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16461 : Forces 16 158 13 [1,6,9,12,8,0,4,0,11,10,0,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step16462 : Forces 16 158 13 [1,6,9,0,8,12,4,0,11,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step16463 : Forces 16 158 13 [1,6,9,0,8,0,4,12,11,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step16464 : Forces 16 158 13 [1,6,9,0,8,0,4,0,11,10,12,0,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x1f7cf62c7b1439892e5a0e54931478e41872083902),(2,p 0x1f7cf62c6b1431892e5a0e4c831478c41852082902),(1,p 0x1f7cf62c6b1431892e5a0e4c831478a41852082902),(2,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16465 : Forces 16 158 13 [1,6,9,0,8,0,4,0,11,10,0,12,0,3,2] [] Required := by
  refine priced 9993 [(265,p 0x1f3dac3e7ad43d6932620e54a31488e41872083902),(177,p 0x1f3dac3e6ad431692a520e4c831478a41852082902),(531,p 0x1f3dac3262d42d692a4a0e44731458a41842082102),(177,p 0x3e7b5864b5a8992838f1cc5162106)] ?_
  decide +kernel

theorem step16466 : Forces 16 158 13 [1,6,9,0,8,0,4,0,11,10,0,0,12,3,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step10270 : Forces 16 158 12 [1,6,9,0,8,0,4,0,11,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16461⟩, True.intro⟩, step16462⟩, True.intro⟩, step16463⟩, True.intro⟩, True.intro⟩, step16464⟩, step16465⟩, step16466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10271 : Forces 16 158 12 [1,6,9,0,8,0,4,0,0,10,11,0,0,3,2] [] Required := by
  refine priced 10003 [(206,p 0x3ef9ec58f628cae5a0e54931478e41862083102),(52,p 0x3ef9ec58f628cae5a0e4c831478c41852082902),(257,p 0x3ef9ec58d628cae5a0e4c831478c41852082902),(258,p 0x3ef9ec58d628cae520e4c831478c41852082902),(52,p 0x3ef9ec58d628cae520e4c831468a41852082902),(412,p 0x1f318c2a89083873182108)] ?_
  decide +kernel

theorem step10272 : Forces 16 158 12 [1,6,9,0,8,0,4,0,0,10,0,11,0,3,2] [] Required := by
  refine priced 9999 [(51,p 0x3e7b587cf5a8fb2620e54a31488e41872083902),(205,p 0x3e7b587cf5a8cae5a0e54931478e41852082902),(513,p 0x3e7b587cc5a8caa520e4c831478a41852082902),(103,p 0x3e7b587cc5a8caa520e4c831468a41852082902),(102,p 0xf9ed6192d6a2a99283911cc5162106),(103,p 0xf9ed6192d6a2a992838f1cc5162106)] ?_
  decide +kernel

theorem step10273 : Forces 16 158 12 [1,6,9,0,8,0,4,0,0,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step4925 : Forces 16 158 11 [1,6,9,0,8,0,4,0,0,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10267⟩, True.intro⟩, step10268⟩, True.intro⟩, step10269⟩, step10270⟩, True.intro⟩, step10271⟩, step10272⟩, step10273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4926 : Forces 16 158 11 [1,6,9,0,8,0,4,0,0,0,10,0,0,3,2] [] Required := by
  refine priced 9998 [(52,p 0x7df3d8b3ecae5a0e54931478e41862083102),(157,p 0x7df3d8b3ecae5a0e4c931478c41852082902),(419,p 0x7df3d8b36cae520e4c831478c41852082902),(262,p 0x7df3d8b32bae520e4c831478a41852082902),(314,p 0x1f318c2eaa2420e3c63142108)] ?_
  decide +kernel

theorem step4927 : Forces 16 158 11 [1,6,9,0,8,0,4,0,0,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(95,p 0x7cf6b0fbefb2620e54a31488e41872083902),(70,p 0x7cf6b0fbecae5a0e54931478e41862083102),(592,p 0x7cf6b0fb2caa520e4c831478a41852082902),(141,p 0x7cf6b0fb2caa520e44831458a41842082102),(24,p 0x7cf6b0cb2baa520e44831458a41842082102),(165,p 0x1f3dac32baa99283911cc5162106)] ?_
  decide +kernel

theorem step4928 : Forces 16 158 11 [1,6,9,0,8,0,4,0,0,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step1880 : Forces 16 158 10 [1,6,9,0,8,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4921⟩, True.intro⟩, step4922⟩, True.intro⟩, step4923⟩, step4924⟩, step4925⟩, step4926⟩, step4927⟩, step4928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1881 : Forces 16 158 10 [1,6,0,9,8,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(39,p 0xfbefbacae5a0e54a31449883c718838c2),(788,p 0xfbefb6cae520e4c8314398834518828c2),(118,p 0xfbecaebae520e4c831439882c518828c2),(39,p 0x7df6575d5250722398a24418820c2),(79,p 0x7d95d54c8420318c1c318818c2)] ?_
  decide +kernel

theorem step1882 : Forces 16 158 10 [1,6,0,0,8,9,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0xfbefbecae5a0e290612828f34618830c2),(1,p 0xfbefb6caa520e290612828f34518828c2),(1,p 0xfb2baa99084091c318818c2)] ?_
  decide +kernel

theorem step1883 : Forces 16 158 10 [1,6,0,0,8,0,4,9,0,0,0,0,0,3,2] [] Required := by
  refine priced 200 [(2,p 0xfbefbec96940b49ca9462913c618830c2),(6,p 0xfbefbec96940b49ca92628f2c518828c2),(2,p 0xfbefb2b96940b49c990628f2c518828c2),(6,p 0xfbefb2b94940a49c990628f2c518828c2),(2,p 0xfbedb2b94940a49c990628f2c518828c2),(1,p 0xfbecb2a94940a49c890628b2c418820c2),(4,p 0x7d95d525290c63091c318818c2)] ?_
  decide +kernel

end Pure16L158
