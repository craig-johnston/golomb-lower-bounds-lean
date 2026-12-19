import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5181 : Forces 16 158 11 [1,6,0,0,0,0,9,0,4,0,8,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b9683954cf34618830c2),(4,p 0xfbe7b166cc524b94839344f34518828c2),(4,p 0xfbe63165cb524a9283913cb24418820c2),(2,p 0x3e6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step10716 : Forces 16 158 12 [1,6,10,0,0,0,9,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step10717 : Forces 16 158 12 [1,6,10,11,0,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x3ef9ec59931492e520e4cf1ca40c51852882942),(370,p 0x7df318b2e5a9254941c89e2948),(370,p 0x7d9318b2e5a924c841c79a2948)] ?_
  decide +kernel

theorem step10718 : Forces 16 158 12 [1,6,10,0,11,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0x3ef9ec59f3d492e5a0e54931478e41862083102),(225,p 0x3ef9ec59931492e520e4c831478c41852082902),(562,p 0x3ef9ec59931492e520e4c831478a41852082902),(337,p 0x3e63185ca5244a103c63142108)] ?_
  decide +kernel

theorem step16747 : Forces 16 158 13 [1,6,10,0,0,11,9,0,4,0,8,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step16748 : Forces 16 158 13 [1,6,10,12,0,11,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62cc98a497290712830f1ca40c51852882942),(1,p 0x1f6cc62cb96a49325071a2948)] ?_
  decide +kernel

theorem step16749 : Forces 16 158 13 [1,6,10,0,12,11,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(215,p 0x1f7cf62cf9ea4992d0714830941478e41872083902),(323,p 0x1f7cf62cc98a497290712830941478c41852082902),(215,p 0x1f7cf62cc98a497290712830841478c41852082902),(322,p 0x1f64c62ca94a4894202108),(323,p 0x7cc630a94a4894202108)] ?_
  decide +kernel

theorem step16750 : Forces 16 158 13 [1,6,10,0,0,11,9,12,4,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step16751 : Forces 16 158 13 [1,6,10,0,0,11,9,0,4,12,8,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step16752 : Forces 16 158 13 [1,6,10,0,0,11,9,0,4,0,8,12,0,3,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step16753 : Forces 16 158 13 [1,6,10,0,0,11,9,0,4,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step10719 : Forces 16 158 12 [1,6,10,0,0,11,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step16747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16748⟩, step16749⟩, True.intro⟩, True.intro⟩, step16750⟩, True.intro⟩, step16751⟩, True.intro⟩, step16752⟩, step16753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10720 : Forces 16 158 12 [1,6,10,0,0,0,9,11,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(167,p 0x3ef9ec599314916a40b51caa678c41852082902),(377,p 0x3ef9ec599314916a40a51c9a668a41852082902),(167,p 0x3ef9cc599314916a40a51c9a668a41852082902),(42,p 0x3ef98c5972d4916a40a51c89e58a41842082102),(544,p 0x1f7cc62cb96a48a52089e58841842082102),(42,p 0x1f64c62cb96a48a52079a58841842082102),(42,p 0xf98c60a5286962108)] ?_
  decide +kernel

theorem step10721 : Forces 16 158 12 [1,6,10,0,0,0,9,0,4,11,8,0,0,3,2] [] Required := by
  refine priced 10003 [(78,p 0x3ef9ec58f6287b1264c41cbaa88e41872083902),(155,p 0x3ef9ec58f6286b125cb41caa678e41872083902),(542,p 0x3ef9ec58d62863125cb41c9a278a41852082902),(155,p 0xf98c61121071e5922106),(155,p 0x3e631821081e5922106),(155,p 0xf98c6084207962108)] ?_
  decide +kernel

theorem step10722 : Forces 16 158 12 [1,6,10,0,0,0,9,0,4,0,8,11,0,3,2] [] Required := by
  refine priced 9999 [(40,p 0x3e7b583dab3e7a9264c41cbaa88e41872083902),(723,p 0x3e7b583dab3662925ca41c9a278c41852082902),(60,p 0x3e7b583dab36629254a41c9a258a41842082102),(101,p 0x3e7b583dab32629254a41c9a258a41842082102),(60,p 0x3e7b583dab32629254a41c99e58841842082102),(20,p 0x1f3dac2e5a9254941c89e58841842082102)] ?_
  decide +kernel

theorem step10723 : Forces 16 158 12 [1,6,10,0,0,0,9,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step5182 : Forces 16 158 11 [1,6,10,0,0,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step10716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10717⟩, step10718⟩, step10719⟩, True.intro⟩, step10720⟩, True.intro⟩, step10721⟩, True.intro⟩, step10722⟩, step10723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5183 : Forces 16 158 11 [1,6,0,10,0,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(120,p 0x7df3d8b3e7a9264c41cbaa49483c718838c2),(60,p 0x7df3d8b3262925cb41ca9e394834518828c2),(539,p 0x7df3d8b3262925ca41c99e394834518828c2),(59,p 0x7df3d8b3262925ca41c99e39482c518828c2),(240,p 0x7df318b2e5a9254941c89e294824418820c2),(60,p 0x1f318c2e5a924c941c796294824318818c2)] ?_
  decide +kernel

theorem step5184 : Forces 16 158 11 [1,6,0,0,10,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 9994 [(120,p 0x7df3d8b3e7a9264b41cb9462913c718838c2),(362,p 0x7df3d8b3662925cb41c992628f34518828c2),(361,p 0x7df3d8b3662925ca41c990628f34518828c2),(964,p 0xd6b418c6)] ?_
  decide +kernel

theorem step10724 : Forces 16 158 12 [1,6,0,0,0,10,9,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x7df3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x7df318b2e5a9254941c420c3cb24418820c2),(2,p 0xf98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step16754 : Forces 16 158 13 [1,6,11,0,0,10,9,0,4,0,8,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step16755 : Forces 16 158 13 [1,6,11,12,0,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62cc98a497290712830f1ca40c51852882942),(1,p 0x1f6cc62cb96a49325071a2948)] ?_
  decide +kernel

theorem step16756 : Forces 16 158 13 [1,6,11,0,12,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(215,p 0x1f7cf62cf9ea4992d0714830941478e41872083902),(323,p 0x1f7cf62cc98a497290712830941478c41852082902),(215,p 0x1f7cf62cc98a497290712830841478c41852082902),(322,p 0x1f64c62ca94a4894202108),(323,p 0x7cc630a94a4894202108)] ?_
  decide +kernel

theorem step16757 : Forces 16 158 13 [1,6,11,0,0,10,9,12,4,0,8,0,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x1f7cf62cf98a48b5205a8e29462678c41862083102),(1,p 0xfbe7b166cc5245a9029472278c41852082902),(2,p 0x7df318b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step16758 : Forces 16 158 13 [1,6,11,0,0,10,9,0,4,12,8,0,0,3,2] [] Required := by
  refine priced 9999 [(219,p 0x1f7cf62c7b143d89325a0e2d062678e41872083902),(327,p 0x1f7cf62c7b1431892e5a0e29062678c41862083102),(328,p 0x7df318b2a4a0e21061e58841842082102),(110,p 0x3ec98c59321071a48841842082102),(164,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step16759 : Forces 16 158 13 [1,6,11,0,0,10,9,0,4,0,8,12,0,3,2] [] Required := by
  refine priced 10005 [(101,p 0x1f3dac1ed59f3d4932620e2d062a88e41872083902),(125,p 0x1f3dac1ed59b31492e520e25062678c41852082902),(327,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(125,p 0x1f3dac1ed59931492e520e25062268a41852082902),(277,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102),(50,p 0x1f3dac1ad5992d492a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step16760 : Forces 16 158 13 [1,6,11,0,0,10,9,0,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 12 15 17 ?_
  decide +kernel

theorem step10725 : Forces 16 158 12 [1,6,11,0,0,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step16754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16755⟩, step16756⟩, True.intro⟩, True.intro⟩, step16757⟩, True.intro⟩, step16758⟩, True.intro⟩, step16759⟩, step16760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10726 : Forces 16 158 12 [1,6,0,11,0,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(208,p 0x3ef9ec59f3949325a0e2d062641483c718838c2),(417,p 0x3ef9ec59931492e520e25061e39482c518828c2),(208,p 0x3ef9ec5992d492e520e25061e39482c518828c2),(209,p 0x3ed98c5972d49264a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step10727 : Forces 16 158 12 [1,6,0,0,11,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(206,p 0x3ef9ec59f3d49325a0e2d061482913c718838c2),(309,p 0x3ef9ec59b31492e520e250612828f34518828c2),(310,p 0x3ef9ec59931492e520e250610828f2c518828c2),(1031,p 0xd6b418c6)] ?_
  decide +kernel

theorem step10728 : Forces 16 158 12 [1,6,0,0,0,10,9,11,4,0,8,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f314916a40b51c528c4cf34618830c2),(4,p 0x1f7cf62cd98a48b520528e44f34518828c2),(4,p 0xfbe63165cb52452903cb24418820c2),(2,p 0x7cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step10729 : Forces 16 158 12 [1,6,0,0,0,10,9,0,4,11,8,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step10730 : Forces 16 158 12 [1,6,0,0,0,10,9,0,4,0,8,11,0,3,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step16761 : Forces 16 158 13 [1,6,0,0,0,10,9,0,4,0,8,0,11,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step16762 : Forces 16 158 13 [1,6,12,0,0,10,9,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step16763 : Forces 16 158 13 [1,6,0,12,0,10,9,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10001 [(130,p 0xf9ec59f3d49325a0e2d062649483c718838c2),(65,p 0xf9ec59f3d49325a0e2d062641483c718838c2),(454,p 0xf9ec59931492e520e25061e394834518828c2),(325,p 0xf9ac5972d492a4a0e25061e314824418820c2),(195,p 0xc630b94a489420294a1c318818c2)] ?_
  decide +kernel

theorem step16764 : Forces 16 158 13 [1,6,0,0,12,10,9,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10002 [(33,p 0xf9ec59f3d49325a0e2d061482933c718838c2),(268,p 0xf9ec59f3d492e5a0e290612828f3c618830c2),(502,p 0xf9ec59931492e520e250612828f34518828c2),(133,p 0x631854a52499083891c318818c2)] ?_
  decide +kernel

theorem step16765 : Forces 16 158 13 [1,6,0,0,0,10,9,12,4,0,8,0,11,3,2] [] Required := by
  refine collision 7 9 12 15 16 ?_
  decide +kernel

theorem step16766 : Forces 16 158 13 [1,6,0,0,0,10,9,0,4,12,8,0,11,3,2] [] Required := by
  refine collision 8 10 12 15 16 ?_
  decide +kernel

theorem step16767 : Forces 16 158 13 [1,6,0,0,0,10,9,0,4,0,8,12,11,3,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step10731 : Forces 16 158 12 [1,6,0,0,0,10,9,0,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step16761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16762⟩, step16763⟩, step16764⟩, True.intro⟩, True.intro⟩, step16765⟩, True.intro⟩, step16766⟩, True.intro⟩, step16767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5185 : Forces 16 158 11 [1,6,0,0,0,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step10724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10725⟩, step10726⟩, step10727⟩, True.intro⟩, True.intro⟩, step10728⟩, True.intro⟩, step10729⟩, True.intro⟩, step10730⟩, step10731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5186 : Forces 16 158 11 [1,6,0,0,0,0,9,10,4,0,8,0,0,3,2] [] Required := by
  refine priced 164 [(1,p 0x7df3d8b3e6292314818a39755344718838c2),(4,p 0x7df3d8b3662922d4816a3954cf34518828c2),(3,p 0x7df3d8b3662922d4814a39344f34518828c2),(4,p 0x7df3d8b3262922d4814a39344d2c518828c2),(6,p 0x3ef98c5972d4914a4113cb24418820c2),(2,p 0x1f318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step5187 : Forces 16 158 11 [1,6,0,0,0,0,9,0,4,10,8,0,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x7df3d8b1ec50f624c9683974d13c718838c2),(1,p 0x7df3d8b1cc50c624b96839544f34518828c2),(1,p 0x7df3d8b18c50c624b9683933cf2c518828c2),(1,p 0x7cc630890838f2c924318818c2),(1,p 0x1f318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step5188 : Forces 16 158 11 [1,6,0,0,0,0,9,0,4,0,8,10,0,3,2] [] Required := by
  refine priced 10003 [(52,p 0x7cf6b07b567cf524d9883995d33c718838c2),(729,p 0x7cf6b07b566cc524b94839344f34518828c2),(209,p 0x7cf6b07b5664c524a9283933cb24418820c2),(52,p 0x421034529418c6),(208,p 0x631818c6)] ?_
  decide +kernel

theorem step10732 : Forces 16 158 12 [1,6,0,0,0,0,9,0,4,0,8,0,10,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step10733 : Forces 16 158 12 [1,6,11,0,0,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 16 [(1,p 0x1f3d8b3262925ca41c99e68a41852082902),(1,p 0x1f318b2e5a924c941c79e58841842082102),(1,p 0xc630a94a4894207962108),(1,p 0x14a5084206962108),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step10734 : Forces 16 158 12 [1,6,0,11,0,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 204 [(4,p 0x1f3d8b3e7a9264b41cba649483c718838c2),(3,p 0x1f3d8b3662925ca41c99e39482c518828c2),(9,p 0x1f3d8b325a925ca41c99e39482c518828c2),(2,p 0x1f318b2e5a9254941c89e294824418820c2),(4,p 0x1b318b2e5a924c941c79a294824418820c2)] ?_
  decide +kernel

theorem step10735 : Forces 16 158 12 [1,6,0,0,11,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(190,p 0x1f3d8b3e72925cb41ca92628f3c618830c2),(126,p 0x1f3d8b3262925ca41c992628f34518828c2),(570,p 0x1f3d8b3262925ca41c990628f2c518828c2),(190,p 0xc630b94a48942078c62891c318818c2),(63,p 0x2a529221080c63091c318818c2)] ?_
  decide +kernel

theorem step16768 : Forces 16 158 13 [1,6,0,0,0,11,9,0,4,0,8,0,10,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step21666 : Forces 16 158 15 [1,6,12,0,0,11,9,0,4,0,8,0,10,3,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e29062678c41862083102),(4,p 0xf9ec59b31492e520e25062278c41852082902),(4,p 0xf98c5972d492a4a0e21061e58841842082102),(2,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step21667 : Forces 16 158 15 [1,6,12,14,0,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10001 [(465,p 0x7cf62cc96a497290712830f1ca40c51852882942),(233,p 0xf98c5972d492a4a0e21061e2948),(930,p 0x7cc62cb96a49325071e2948),(698,p 0xa94a488420294a)] ?_
  decide +kernel

theorem step25358 : Forces 16 158 17 [1,6,12,0,14,11,9,0,4,0,8,0,10,3,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step25359 : Forces 16 158 17 [1,6,12,16,14,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine collision 1 4 4 7 34 ?_
  decide +kernel

theorem step25360 : Forces 16 158 17 [1,6,12,0,14,11,9,16,4,0,8,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step25361 : Forces 16 158 17 [1,6,12,0,14,11,9,0,4,16,8,0,10,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step25362 : Forces 16 158 17 [1,6,12,0,14,11,9,0,4,0,8,16,10,3,2] [] Required := by
  refine collision 4 7 10 13 34 ?_
  decide +kernel

theorem step23547 : Forces 16 158 16 [1,6,12,0,14,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step25358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25360⟩, True.intro⟩, step25361⟩, True.intro⟩, step25362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21668 : Forces 16 158 15 [1,6,12,0,14,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 12 15 ?_ step23547
  decide +kernel

theorem step21669 : Forces 16 158 15 [1,6,12,0,0,11,9,14,4,0,8,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step21670 : Forces 16 158 15 [1,6,12,0,0,11,9,0,4,14,8,0,10,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step21671 : Forces 16 158 15 [1,6,12,0,0,11,9,0,4,0,8,14,10,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e29062678c41862083102),(4,p 0x1b31492e520e25062278c41852082902),(4,p 0x172d492a4a0e21061e58841842082102),(2,p 0x52942108162108)] ?_
  decide +kernel

theorem step19682 : Forces 16 158 14 [1,6,12,0,0,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step21666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21667⟩, step21668⟩, True.intro⟩, True.intro⟩, step21669⟩, True.intro⟩, step21670⟩, True.intro⟩, step21671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16769 : Forces 16 158 13 [1,6,12,0,0,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 12 14 ?_ step19682
  decide +kernel

theorem step16770 : Forces 16 158 13 [1,6,0,12,0,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10001 [(130,p 0xf9ec59f3d49325a0e2d062649483c718838c2),(65,p 0xf9ec59f3d49325a0e2d062641483c718838c2),(454,p 0xf9ec59931492e520e25061e394834518828c2),(325,p 0xf9ac5972d492a4a0e25061e314824418820c2),(195,p 0xc630b94a489420294a1c318818c2)] ?_
  decide +kernel

theorem step16771 : Forces 16 158 13 [1,6,0,0,12,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10002 [(33,p 0xf9ec59f3d49325a0e2d061482933c718838c2),(268,p 0xf9ec59f3d492e5a0e290612828f3c618830c2),(502,p 0xf9ec59931492e520e250612828f34518828c2),(133,p 0x631854a52499083891c318818c2)] ?_
  decide +kernel

theorem step16772 : Forces 16 158 13 [1,6,0,0,0,11,9,12,4,0,8,0,10,3,2] [] Required := by
  refine priced 9999 [(952,p 0x7cf62cd96a48b5205a8e44f2c518828c2),(477,p 0xc63052942c91c318818c2)] ?_
  decide +kernel

theorem step16773 : Forces 16 158 13 [1,6,0,0,0,11,9,0,4,12,8,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step16774 : Forces 16 158 13 [1,6,0,0,0,11,9,0,4,0,8,12,10,3,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step10736 : Forces 16 158 12 [1,6,0,0,0,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step16768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16769⟩, step16770⟩, step16771⟩, True.intro⟩, True.intro⟩, step16772⟩, True.intro⟩, step16773⟩, True.intro⟩, step16774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10737 : Forces 16 158 12 [1,6,0,0,0,0,9,11,4,0,8,0,10,3,2] [] Required := by
  refine collision 7 9 12 15 15 ?_
  decide +kernel

theorem step10738 : Forces 16 158 12 [1,6,0,0,0,0,9,0,4,11,8,0,10,3,2] [] Required := by
  refine collision 8 10 12 15 15 ?_
  decide +kernel

theorem step10739 : Forces 16 158 12 [1,6,0,0,0,0,9,0,4,0,8,11,10,3,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step5189 : Forces 16 158 11 [1,6,0,0,0,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step10732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10733⟩, step10734⟩, step10735⟩, step10736⟩, True.intro⟩, step10737⟩, True.intro⟩, step10738⟩, True.intro⟩, step10739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1984 : Forces 16 158 10 [1,6,0,0,0,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step5181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5182⟩, step5183⟩, step5184⟩, step5185⟩, True.intro⟩, step5186⟩, True.intro⟩, step5187⟩, True.intro⟩, step5188⟩, step5189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1985 : Forces 16 158 10 [1,6,0,0,0,0,0,9,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(107,p 0xfbe7b167cd52462905d74cf34618830c2),(171,p 0xfbe7b167cc5245a905d54cf34618830c2),(53,p 0xfbe7b1664c5245a9055344d2c518828c2),(545,p 0xfbe7b1664b5245a9055344d2c518828c2),(53,p 0xfbe7b1664b5245a9055334d2c518828c2),(86,p 0xfb663165cb52452904d134b24418820c2),(96,p 0xf6b452943cd2c91c318818c2),(64,p 0xd6b4318c)] ?_
  decide +kernel

theorem step1986 : Forces 16 158 10 [1,6,0,0,0,0,0,0,4,9,8,0,0,3,2] [] Required := by
  refine priced 10002 [(172,p 0xfbe7b163d8a1ec4995d74cf34618830c2),(345,p 0xfbe7b163d8a18c4975d54cf34618830c2),(173,p 0xfbe7b16358a18c49755344f34518828c2),(172,p 0x3ec98c5954cf34b24418820c2),(345,p 0xf98c6113cd2c91c318818c2)] ?_
  decide +kernel

theorem step1987 : Forces 16 158 10 [1,6,0,0,0,0,0,0,4,0,8,9,0,3,2] [] Required := by
  refine priced 10000 [(55,p 0xf9ed60f6acf9ea4996574cf34618830c2),(55,p 0xf9ed60f6acd98a4975534cf34518828c2),(714,p 0xf9ed60f6acd98a49755344f34518828c2),(55,p 0xf9ed60f6acc98a4974d344b24418820c2),(110,p 0xf9ed60f6acc98a4954d33cb24418820c2),(220,p 0x3c631818c6)] ?_
  decide +kernel

theorem step5190 : Forces 16 158 11 [1,6,0,0,0,0,0,0,4,0,8,0,9,3,2] [10] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4975d54cf34618830c2),(4,p 0x7cf62cd98a49755344f34518828c2),(4,p 0x7cc62cb96a4954d13cb24418820c2),(2,p 0x318c14a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step5191 : Forces 16 158 11 [1,6,10,0,0,0,0,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x18c60a52889e6962108)] ?_
  decide +kernel

theorem step5192 : Forces 16 158 11 [1,6,0,10,0,0,0,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 9997 [(204,p 0x3e7b167cf524baeaa239483c618830c2),(612,p 0x3e7b1664b524baa99e39482c518828c2),(204,p 0x3e6b165cb524ba699e31482c418820c2),(409,p 0x529444f34529418c6)] ?_
  decide +kernel

theorem step5193 : Forces 16 158 11 [1,6,0,0,10,0,0,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 10003 [(165,p 0x3e7b167cf524baea92628f3c618830c2),(282,p 0x3e7b166cc524baa992628f34518828c2),(24,p 0x3e7b166cc524baa990628f34518828c2),(282,p 0x3e7b1664c524baa990628f34518828c2),(94,p 0x3e7b1664c524baa990628d2c518828c2),(235,p 0x631854a52499e68c62891c318818c2),(142,p 0x1529492678c63091c318818c2)] ?_
  decide +kernel

theorem step10740 : Forces 16 158 12 [1,6,0,0,0,10,0,0,4,0,8,0,9,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step10741 : Forces 16 158 12 [1,6,11,0,0,10,0,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 10001 [(581,p 0x1f3d8b3262925d524e61e78c41852082902),(233,p 0x1f3d8b3262925d324e61e68a41842082102),(116,p 0x1f398b2e5a9255324e61e68a41842082102),(117,p 0xc630b96a4933c73986922106),(930,p 0x318c2a52924cf1ce61a2108)] ?_
  decide +kernel

theorem step10742 : Forces 16 158 12 [1,6,0,11,0,10,0,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 9998 [(101,p 0x1f3d8b3e7a926572ce62649483c618830c2),(67,p 0x1f3d8b3e7a926572ce62641483c618830c2),(472,p 0x1f3d8b3262925d524e61e394834518828c2),(471,p 0x1f318b2e5a9255320e61e314824418820c2),(67,p 0xc630b94a4933c7398314a24318818c2)] ?_
  decide +kernel

theorem step10743 : Forces 16 158 12 [1,6,0,0,11,10,0,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 10002 [(103,p 0x1f3d8b3e7a925d728e612728f3c618830c2),(103,p 0x1f3d8b3e62925d728e612728f34618830c2),(206,p 0x1f3d8b3662925d524e612728f34518828c2),(207,p 0x1f3d8b3662925d524e610728f34518828c2),(206,p 0x1f3d8b3262925d524e610728f34518828c2),(412,p 0x18c61529492678e73091c318818c2)] ?_
  decide +kernel

theorem step19683 : Forces 16 158 14 [1,6,0,0,0,10,11,0,4,0,8,0,9,3,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step19684 : Forces 16 158 14 [1,6,13,0,0,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 10000 [(217,p 0xf9ec59f3d492e5a0e29062678e41862083102),(653,p 0xf9ec5972d492a4a0e25061e68a41842082102),(434,p 0x318c2e529225081a2108),(870,p 0x318c2a52922508162108),(1087,p 0x162108)] ?_
  decide +kernel

theorem step23548 : Forces 16 158 16 [1,6,0,13,0,10,11,0,4,0,8,0,9,3,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step23549 : Forces 16 158 16 [1,6,15,13,0,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step23550 : Forces 16 158 16 [1,6,0,13,15,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 9995 [(208,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(209,p 0x3e7b166cc524b948389418420a34518828c2),(416,p 0x3e7b1664c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step23551 : Forces 16 158 16 [1,6,0,13,0,10,11,15,4,0,8,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x3e7b165cb5245a9029471e31482c418820c2),(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step23552 : Forces 16 158 16 [1,6,0,13,0,10,11,0,4,15,8,0,9,3,2] [] Required := by
  refine priced 9996 [(526,p 0x7cf62c7b143d89325a0e2d0626394834618830c2),(1053,p 0x18c609420294a1c318818c2)] ?_
  decide +kernel

theorem step23553 : Forces 16 158 16 [1,6,0,13,0,10,11,0,4,0,8,15,9,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step21672 : Forces 16 158 15 [1,6,0,13,0,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step23548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23549⟩, True.intro⟩, step23550⟩, True.intro⟩, True.intro⟩, step23551⟩, True.intro⟩, step23552⟩, True.intro⟩, step23553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19685 : Forces 16 158 14 [1,6,0,13,0,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 12 15 ?_ step21672
  decide +kernel

theorem step19686 : Forces 16 158 14 [1,6,0,0,13,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 25 [(1,p 0xf9ec59f3d49325a0e2d061482933c718838c2),(1,p 0x7cf62cb96a495250712830d2c418820c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step19687 : Forces 16 158 14 [1,6,0,0,0,10,11,13,4,0,8,0,9,3,2] [] Required := by
  refine priced 10001 [(323,p 0xf9ec59f314916a40b51c528c4cf34618830c2),(322,p 0x7cf62cb96a48b520528e44f2c418820c2),(645,p 0x3e63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step19688 : Forces 16 158 14 [1,6,0,0,0,10,11,0,4,13,8,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step19689 : Forces 16 158 14 [1,6,0,0,0,10,11,0,4,0,8,13,9,3,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step16775 : Forces 16 158 13 [1,6,0,0,0,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step19683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19684⟩, step19685⟩, step19686⟩, True.intro⟩, True.intro⟩, step19687⟩, True.intro⟩, step19688⟩, True.intro⟩, step19689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10744 : Forces 16 158 12 [1,6,0,0,0,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 12 14 ?_ step16775
  decide +kernel

theorem step10745 : Forces 16 158 12 [1,6,0,0,0,10,0,11,4,0,8,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a922d482649cc3cd2c418820c2),(1,p 0xa94a48739c59218c6),(1,p 0x739c59218c6)] ?_
  decide +kernel

theorem step10746 : Forces 16 158 12 [1,6,0,0,0,10,0,0,4,11,8,0,9,3,2] [] Required := by
  refine priced 9997 [(526,p 0x1f3d8b1ec50f624cae59cc4cf3c618830c2),(1053,p 0xc63099e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step10747 : Forces 16 158 12 [1,6,0,0,0,10,0,0,4,0,8,11,9,3,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step5194 : Forces 16 158 11 [1,6,0,0,0,10,0,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step10740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10741⟩, step10742⟩, step10743⟩, True.intro⟩, step10744⟩, step10745⟩, True.intro⟩, step10746⟩, True.intro⟩, step10747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10748 : Forces 16 158 12 [1,6,0,0,0,0,10,0,4,0,8,0,9,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step10749 : Forces 16 158 12 [1,6,11,0,0,0,10,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 16 [(1,p 0x1f3d8b3262925ca41c99e68a41852082902),(1,p 0x1f318b2e5a924c941c79e58841842082102),(1,p 0xc630a94a4894207962108),(1,p 0x14a5084206962108),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step10750 : Forces 16 158 12 [1,6,0,11,0,0,10,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 204 [(4,p 0x1f3d8b3e7a9264b41cba649483c718838c2),(3,p 0x1f3d8b3662925ca41c99e39482c518828c2),(9,p 0x1f3d8b325a925ca41c99e39482c518828c2),(2,p 0x1f318b2e5a9254941c89e294824418820c2),(4,p 0x1b318b2e5a924c941c79a294824418820c2)] ?_
  decide +kernel

theorem step10751 : Forces 16 158 12 [1,6,0,0,11,0,10,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x1f3d8b3262925ca41c990628f2c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step19690 : Forces 16 158 14 [1,6,0,0,0,11,10,0,4,0,8,0,9,3,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step19691 : Forces 16 158 14 [1,6,13,0,0,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 10000 [(217,p 0xf9ec59f3d492e5a0e29062678e41862083102),(653,p 0xf9ec5972d492a4a0e25061e68a41842082102),(434,p 0x318c2e529225081a2108),(870,p 0x318c2a52922508162108),(1087,p 0x162108)] ?_
  decide +kernel

theorem step19692 : Forces 16 158 14 [1,6,0,13,0,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec59931492e520e25061e39482c518828c2),(1,p 0x294a10840529418c6)] ?_
  decide +kernel

theorem step19693 : Forces 16 158 14 [1,6,0,0,13,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 9997 [(152,p 0xf9ec59f3d49325a0e2d061482933c718838c2),(75,p 0xf9ec59f3d49325a0e2d061282913c618830c2),(76,p 0xf9ec59b31492e520e250610828f34518828c2),(530,p 0xf9ec59931492e520e250610828f2c518828c2),(1212,p 0x18c6)] ?_
  decide +kernel

theorem step19694 : Forces 16 158 14 [1,6,0,0,0,11,10,13,4,0,8,0,9,3,2] [] Required := by
  refine priced 10001 [(323,p 0xf9ec59f314916a40b51c528c4cf34618830c2),(322,p 0x7cf62cb96a48b520528e44f2c418820c2),(645,p 0x3e63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step19695 : Forces 16 158 14 [1,6,0,0,0,11,10,0,4,13,8,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step19696 : Forces 16 158 14 [1,6,0,0,0,11,10,0,4,0,8,13,9,3,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step16776 : Forces 16 158 13 [1,6,0,0,0,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step19690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19691⟩, step19692⟩, step19693⟩, True.intro⟩, True.intro⟩, step19694⟩, True.intro⟩, step19695⟩, True.intro⟩, step19696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10752 : Forces 16 158 12 [1,6,0,0,0,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 12 14 ?_ step16776
  decide +kernel

theorem step10753 : Forces 16 158 12 [1,6,0,0,0,0,10,11,4,0,8,0,9,3,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4816a39344f2c518828c2),(477,p 0x318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step10754 : Forces 16 158 12 [1,6,0,0,0,0,10,0,4,11,8,0,9,3,2] [] Required := by
  refine priced 10001 [(240,p 0x1f3d8b1ec50f624c9683975533c618830c2),(337,p 0x1f3d8b1ec50f624b9683953cf34518828c2),(529,p 0x318c12840f2c91c318818c2),(913,p 0x21081a59218c6),(96,p 0x18c61218c6),(914,p 0x1218c6)] ?_
  decide +kernel

theorem step10755 : Forces 16 158 12 [1,6,0,0,0,0,10,0,4,0,8,11,9,3,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step5195 : Forces 16 158 11 [1,6,0,0,0,0,10,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step10748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10749⟩, step10750⟩, step10751⟩, step10752⟩, True.intro⟩, step10753⟩, True.intro⟩, step10754⟩, True.intro⟩, step10755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5196 : Forces 16 158 11 [1,6,0,0,0,0,0,10,4,0,8,0,9,3,2] [] Required := by
  refine collision 7 9 12 15 14 ?_
  decide +kernel

theorem step5197 : Forces 16 158 11 [1,6,0,0,0,0,0,0,4,10,8,0,9,3,2] [] Required := by
  refine collision 8 10 12 15 14 ?_
  decide +kernel

theorem step5198 : Forces 16 158 11 [1,6,0,0,0,0,0,0,4,0,8,10,9,3,2] [] Required := by
  refine priced 118 [(4,p 0xf98a4975d54cf34618830c2),(4,p 0xd98a49755344f34518828c2),(4,p 0xb96a4954d13cb24418820c2),(2,p 0x14a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step1988 : Forces 16 158 10 [1,6,0,0,0,0,0,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step5190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5191⟩, step5192⟩, step5193⟩, step5194⟩, step5195⟩, step5196⟩, True.intro⟩, step5197⟩, True.intro⟩, step5198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step876 : Forces 16 158 9 [1,6,0,0,0,0,0,0,4,0,0,8,0,3,2] [] Required := by
  refine priced 9999 [(31,p 0x1f3dac3ef9ea4996575513c718838c2),(63,p 0x1f3dac3ef9ea4995d554f3c618830c2),(56,p 0x1f3dac3ef9ea49955554f3c618830c2),(63,p 0x1f3dac3ef9ca4995554cf34618830c2),(48,p 0x1f3dac3ec98a4975554cf34518828c2),(416,p 0x1f3dac3ec98a49555344d34518828c2),(73,p 0x1f3dac3ec98a4955533cd2c418820c2),(46,p 0x1f3dac32c96a4954d13cd2c418820c2),(247,p 0x1f3dac32b96a4954d13cb24418820c2),(46,p 0x1f3dac32b96a4954cf3cb24418820c2)] ?_
  decide +kernel

end Pure16L158
