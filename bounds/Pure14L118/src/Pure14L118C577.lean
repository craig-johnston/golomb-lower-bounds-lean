import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33871 : Forces 14 118 11 [1,4,0,0,3,9,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step33872 : Forces 14 118 11 [1,4,10,0,3,9,0,7,0,0,0,6,2] [] Required := by
  refine priced 10001 [(34,p 0x6db6cc4a0a92730939488c41862083102),(275,p 0x6db6cc4a0a92730939478c41862083102),(35,p 0x6db5ca4a0a92730939478c41862083102),(515,p 0x6db5ca4a0990730839468c41852082902),(172,p 0xdaa992940839c2908),(2234,p 0x175494a439ce)] ?_
  decide +kernel

theorem step33873 : Forces 14 118 11 [1,4,0,10,3,9,0,7,0,0,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0x6db6cb4a0a92730839441c834618830c2),(834,p 0x195494a439ce)] ?_
  decide +kernel

theorem step33874 : Forces 14 118 11 [1,4,0,0,3,9,10,7,0,0,0,6,2] [] Required := by
  refine priced 9998 [(526,p 0x6db6cc4a0524e29261492913c618830c2),(1053,p 0xdae992940b1c318818c2)] ?_
  decide +kernel

theorem step33875 : Forces 14 118 11 [1,4,0,0,3,9,0,7,10,0,0,6,2] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step64761 : Forces 14 118 12 [1,4,0,0,3,9,0,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step149858 : Forces 14 118 14 [1,4,11,0,3,9,0,7,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step149859 : Forces 14 118 14 [1,4,11,13,3,9,0,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step167828 : Forces 14 118 15 [1,4,11,0,3,9,13,7,0,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167829 : Forces 14 118 15 [1,4,11,14,3,9,13,7,0,10,0,6,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step167830 : Forces 14 118 15 [1,4,11,0,3,9,13,7,14,10,0,6,2] [] Required := by
  refine priced 9997 [(769,p 0x1b356a1ab48b5a078c41862083102),(1539,p 0x5ad6)] ?_
  decide +kernel

theorem step167831 : Forces 14 118 15 [1,4,11,0,3,9,13,7,0,10,14,6,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step149860 : Forces 14 118 14 [1,4,11,0,3,9,13,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step167828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167830⟩, True.intro⟩, step167831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149861 : Forces 14 118 14 [1,4,11,0,3,9,0,7,13,10,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step167832 : Forces 14 118 15 [1,4,11,0,3,9,0,7,0,10,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step167833 : Forces 14 118 15 [1,4,11,14,3,9,0,7,0,10,13,6,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step167834 : Forces 14 118 15 [1,4,11,0,3,9,14,7,0,10,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step167835 : Forces 14 118 15 [1,4,11,0,3,9,0,7,14,10,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step149862 : Forces 14 118 14 [1,4,11,0,3,9,0,7,0,10,13,6,2] [] Required := by
  refine splitGap ?_ step167832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167833⟩, True.intro⟩, True.intro⟩, step167834⟩, True.intro⟩, step167835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111716 : Forces 14 118 13 [1,4,11,0,3,9,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step149858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149859⟩, True.intro⟩, True.intro⟩, step149860⟩, True.intro⟩, step149861⟩, True.intro⟩, step149862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64762 : Forces 14 118 12 [1,4,11,0,3,9,0,7,0,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step111716
  decide +kernel

theorem step64763 : Forces 14 118 12 [1,4,0,11,3,9,0,7,0,10,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad46cb4a0a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step149863 : Forces 14 118 14 [1,4,0,0,3,9,11,7,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step149864 : Forces 14 118 14 [1,4,13,0,3,9,11,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step149865 : Forces 14 118 14 [1,4,0,13,3,9,11,7,0,10,0,6,2] [] Required := by
  refine priced 10000 [(248,p 0xd9ab51b31281493894984a4a34618828c2),(249,p 0xd9ab51b2d281493894984a4a2c518828c2),(404,p 0x366ad45ca4a04a4e2c518828c2),(31,p 0x1b356a2a52501c318818c2),(31,p 0x1b316a2a4a501c318818c2),(341,p 0x1b2d6a2a4a501c318818c2),(62,p 0x1b2d6a264a501c318818c2)] ?_
  decide +kernel

theorem step149866 : Forces 14 118 14 [1,4,0,0,3,9,11,7,13,10,0,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step149867 : Forces 14 118 14 [1,4,0,0,3,9,11,7,0,10,13,6,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step111717 : Forces 14 118 13 [1,4,0,0,3,9,11,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step149863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149864⟩, step149865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149866⟩, True.intro⟩, step149867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64764 : Forces 14 118 12 [1,4,0,0,3,9,11,7,0,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step111717
  decide +kernel

theorem step64765 : Forces 14 118 12 [1,4,0,0,3,9,0,7,11,10,0,6,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435691ab41528e612728f34618830c2),(454,p 0x366ad4356916b41524e610728d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step149868 : Forces 14 118 14 [1,4,0,0,3,9,0,7,0,10,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step149869 : Forces 14 118 14 [1,4,13,0,3,9,0,7,0,10,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step149870 : Forces 14 118 14 [1,4,0,13,3,9,0,7,0,10,11,6,2] [] Required := by
  refine priced 10001 [(463,p 0x6cd4a0a92730939441c834618830c2),(185,p 0x6cb4a0992730839439c834618830c2),(556,p 0x2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step149871 : Forces 14 118 14 [1,4,0,0,3,9,13,7,0,10,11,6,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step149872 : Forces 14 118 14 [1,4,0,0,3,9,0,7,13,10,11,6,2] [] Required := by
  refine priced 10003 [(667,p 0x1524e612728f34618830c2),(666,p 0x111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step111718 : Forces 14 118 13 [1,4,0,0,3,9,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step149868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149869⟩, step149870⟩, True.intro⟩, True.intro⟩, step149871⟩, True.intro⟩, step149872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64766 : Forces 14 118 12 [1,4,0,0,3,9,0,7,0,10,11,6,2] [] Required := by
  refine advance 4 6 ?_ step111718
  decide +kernel

theorem step33876 : Forces 14 118 11 [1,4,0,0,3,9,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step64761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64762⟩, step64763⟩, True.intro⟩, True.intro⟩, step64764⟩, True.intro⟩, step64765⟩, True.intro⟩, step64766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64767 : Forces 14 118 12 [1,4,0,0,3,9,0,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step64768 : Forces 14 118 12 [1,4,11,0,3,9,0,7,0,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step64769 : Forces 14 118 12 [1,4,0,11,3,9,0,7,0,0,10,6,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step64770 : Forces 14 118 12 [1,4,0,0,3,9,11,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step64771 : Forces 14 118 12 [1,4,0,0,3,9,0,7,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step149873 : Forces 14 118 14 [1,4,0,0,3,9,0,7,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step149874 : Forces 14 118 14 [1,4,13,0,3,9,0,7,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step149875 : Forces 14 118 14 [1,4,0,13,3,9,0,7,0,11,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step149876 : Forces 14 118 14 [1,4,0,0,3,9,13,7,0,11,10,6,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step149877 : Forces 14 118 14 [1,4,0,0,3,9,0,7,13,11,10,6,2] [] Required := by
  refine priced 10003 [(667,p 0x1524e612728f34618830c2),(666,p 0x111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step111719 : Forces 14 118 13 [1,4,0,0,3,9,0,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step149873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149874⟩, step149875⟩, True.intro⟩, True.intro⟩, step149876⟩, True.intro⟩, step149877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64772 : Forces 14 118 12 [1,4,0,0,3,9,0,7,0,11,10,6,2] [] Required := by
  refine advance 4 6 ?_ step111719
  decide +kernel

theorem step33877 : Forces 14 118 11 [1,4,0,0,3,9,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step64767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64768⟩, step64769⟩, True.intro⟩, True.intro⟩, step64770⟩, True.intro⟩, step64771⟩, step64772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18031 : Forces 14 118 10 [1,4,0,0,3,9,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step33871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33872⟩, step33873⟩, True.intro⟩, True.intro⟩, step33874⟩, True.intro⟩, step33875⟩, step33876⟩, step33877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33878 : Forces 14 118 11 [1,4,0,0,3,0,9,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step64773 : Forces 14 118 12 [1,4,10,0,3,0,9,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step64774 : Forces 14 118 12 [1,4,10,11,3,0,9,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step64775 : Forces 14 118 12 [1,4,10,0,3,11,9,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step111720 : Forces 14 118 13 [1,4,10,0,3,0,9,7,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step111721 : Forces 14 118 13 [1,4,10,12,3,0,9,7,11,0,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step111722 : Forces 14 118 13 [1,4,10,0,3,12,9,7,11,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step149878 : Forces 14 118 14 [1,4,10,0,3,0,9,7,11,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149879 : Forces 14 118 14 [1,4,10,13,3,0,9,7,11,12,0,6,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step149880 : Forces 14 118 14 [1,4,10,0,3,13,9,7,11,12,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step149881 : Forces 14 118 14 [1,4,10,0,3,0,9,7,11,12,13,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c931468a41852082902)] ?_
  decide +kernel

theorem step111723 : Forces 14 118 13 [1,4,10,0,3,0,9,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step149878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149879⟩, True.intro⟩, step149880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111724 : Forces 14 118 13 [1,4,10,0,3,0,9,7,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step64776 : Forces 14 118 12 [1,4,10,0,3,0,9,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step111720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111721⟩, True.intro⟩, step111722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111723⟩, step111724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111725 : Forces 14 118 13 [1,4,10,0,3,0,9,7,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111726 : Forces 14 118 13 [1,4,10,12,3,0,9,7,0,11,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step111727 : Forces 14 118 13 [1,4,10,0,3,12,9,7,0,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step149882 : Forces 14 118 14 [1,4,10,0,3,0,9,7,12,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149883 : Forces 14 118 14 [1,4,10,13,3,0,9,7,12,11,0,6,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step149884 : Forces 14 118 14 [1,4,10,0,3,13,9,7,12,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step149885 : Forces 14 118 14 [1,4,10,0,3,0,9,7,12,11,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step111728 : Forces 14 118 13 [1,4,10,0,3,0,9,7,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step149882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149883⟩, True.intro⟩, step149884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149886 : Forces 14 118 14 [1,4,10,0,3,0,9,7,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step149887 : Forces 14 118 14 [1,4,10,13,3,0,9,7,0,11,12,6,2] [] Required := by
  refine collision 0 5 9 13 31 ?_
  decide +kernel

theorem step149888 : Forces 14 118 14 [1,4,10,0,3,13,9,7,0,11,12,6,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step149889 : Forces 14 118 14 [1,4,10,0,3,0,9,7,13,11,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step111729 : Forces 14 118 13 [1,4,10,0,3,0,9,7,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step149886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149887⟩, True.intro⟩, step149888⟩, True.intro⟩, True.intro⟩, step149889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64777 : Forces 14 118 12 [1,4,10,0,3,0,9,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step111725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111726⟩, True.intro⟩, step111727⟩, True.intro⟩, True.intro⟩, step111728⟩, True.intro⟩, step111729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64778 : Forces 14 118 12 [1,4,10,0,3,0,9,7,0,0,11,6,2] [] Required := by
  refine priced 2 [(1,p 0xba64a503463142908)] ?_
  decide +kernel

theorem step33879 : Forces 14 118 11 [1,4,10,0,3,0,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step64773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64774⟩, True.intro⟩, step64775⟩, True.intro⟩, True.intro⟩, step64776⟩, step64777⟩, step64778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33880 : Forces 14 118 11 [1,4,0,10,3,0,9,7,0,0,0,6,2] [] Required := by
  refine priced 10003 [(256,p 0x6db6cb4a0524e4c9314418834518828c2),(513,p 0x6db6cb4a0524e4c8314398834518828c2),(257,p 0x6db54a4a04a4e44831431882c518828c2)] ?_
  decide +kernel

theorem step33881 : Forces 14 118 11 [1,4,0,0,3,10,9,7,0,0,0,6,2] [] Required := by
  refine priced 10006 [(556,p 0x6db6cb4a0524e252612929134618830c2),(1111,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step64779 : Forces 14 118 12 [1,4,0,0,3,0,9,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step64780 : Forces 14 118 12 [1,4,11,0,3,0,9,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step64781 : Forces 14 118 12 [1,4,0,11,3,0,9,7,10,0,0,6,2] [] Required := by
  refine priced 4999 [(86,p 0x36d9aa48b520528e4c9314418834518828c2),(259,p 0x36d9aa48b520528e4c8314398834518828c2),(172,p 0x1b6cb524529044831439882c518828c2)] ?_
  decide +kernel

theorem step64782 : Forces 14 118 12 [1,4,0,0,3,11,9,7,10,0,0,6,2] [] Required := by
  refine priced 9998 [(86,p 0x36d9aa48d5205a8e294614a2913c618830c2),(345,p 0xdb66a922d4814a3913c618830c2),(86,p 0xdb66a922d4814a39134618830c2),(86,p 0x36c94a48d1c318818c2),(1035,p 0x36b94a48b1c318818c2)] ?_
  decide +kernel

theorem step64783 : Forces 14 118 12 [1,4,0,0,3,0,9,7,10,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step64784 : Forces 14 118 12 [1,4,0,0,3,0,9,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step33882 : Forces 14 118 11 [1,4,0,0,3,0,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step64779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64780⟩, step64781⟩, True.intro⟩, step64782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64783⟩, step64784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64785 : Forces 14 118 12 [1,4,0,0,3,0,9,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step64786 : Forces 14 118 12 [1,4,11,0,3,0,9,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step64787 : Forces 14 118 12 [1,4,0,11,3,0,9,7,0,10,0,6,2] [] Required := by
  refine priced 49 [(2,p 0x366ad46cb4a0524e4c8314418834518828c2),(2,p 0x366ad46cb4a0524e4c8314398834518828c2),(1,p 0x366ad454a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step111730 : Forces 14 118 13 [1,4,0,0,3,11,9,7,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step111731 : Forces 14 118 13 [1,4,12,0,3,11,9,7,0,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step111732 : Forces 14 118 13 [1,4,0,12,3,11,9,7,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step111733 : Forces 14 118 13 [1,4,0,0,3,11,9,7,12,10,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x6cd5a86ad2356816b38f34618830c2),(416,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step111734 : Forces 14 118 13 [1,4,0,0,3,11,9,7,0,10,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step64788 : Forces 14 118 12 [1,4,0,0,3,11,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step111730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111731⟩, step111732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111733⟩, True.intro⟩, step111734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64789 : Forces 14 118 12 [1,4,0,0,3,0,9,7,11,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step111735 : Forces 14 118 13 [1,4,0,0,3,0,9,7,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step111736 : Forces 14 118 13 [1,4,12,0,3,0,9,7,0,10,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step111737 : Forces 14 118 13 [1,4,0,12,3,0,9,7,0,10,11,6,2] [] Required := by
  refine priced 9998 [(345,p 0x6cb4a0524e4c8314418834518828c2),(345,p 0x6cb4a0524e4c8314398834518828c2),(344,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step111738 : Forces 14 118 13 [1,4,0,0,3,12,9,7,0,10,11,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step111739 : Forces 14 118 13 [1,4,0,0,3,0,9,7,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step64790 : Forces 14 118 12 [1,4,0,0,3,0,9,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step111735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111736⟩, step111737⟩, True.intro⟩, step111738⟩, True.intro⟩, True.intro⟩, step111739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33883 : Forces 14 118 11 [1,4,0,0,3,0,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step64785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64786⟩, step64787⟩, True.intro⟩, step64788⟩, True.intro⟩, True.intro⟩, step64789⟩, True.intro⟩, step64790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33884 : Forces 14 118 11 [1,4,0,0,3,0,9,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step18032 : Forces 14 118 10 [1,4,0,0,3,0,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step33878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33879⟩, step33880⟩, True.intro⟩, step33881⟩, True.intro⟩, True.intro⟩, step33882⟩, step33883⟩, step33884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33885 : Forces 14 118 11 [1,4,0,0,3,0,0,7,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step64791 : Forces 14 118 12 [1,4,10,0,3,0,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step64792 : Forces 14 118 12 [1,4,10,11,3,0,0,7,9,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step64793 : Forces 14 118 12 [1,4,10,0,3,11,0,7,9,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step111740 : Forces 14 118 13 [1,4,10,0,3,0,11,7,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step111741 : Forces 14 118 13 [1,4,10,12,3,0,11,7,9,0,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step111742 : Forces 14 118 13 [1,4,10,0,3,12,11,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step111743 : Forces 14 118 13 [1,4,10,0,3,0,11,7,9,12,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step111744 : Forces 14 118 13 [1,4,10,0,3,0,11,7,9,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step64794 : Forces 14 118 12 [1,4,10,0,3,0,11,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step111740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111741⟩, True.intro⟩, step111742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111743⟩, step111744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64795 : Forces 14 118 12 [1,4,10,0,3,0,0,7,9,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c931468c41852082902)] ?_
  decide +kernel

theorem step64796 : Forces 14 118 12 [1,4,10,0,3,0,0,7,9,0,11,6,2] [] Required := by
  refine priced 10002 [(667,p 0x1b2d4914a41344831468a41852082902),(1333,p 0xb94a4913463142908),(1333,p 0x14a5113463142108)] ?_
  decide +kernel

theorem step33886 : Forces 14 118 11 [1,4,10,0,3,0,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step64791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64792⟩, True.intro⟩, step64793⟩, step64794⟩, True.intro⟩, True.intro⟩, step64795⟩, step64796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33887 : Forces 14 118 11 [1,4,0,10,3,0,0,7,9,0,0,6,2] [] Required := by
  refine priced 10004 [(244,p 0x6db354918a4154c9314418834618830c2),(488,p 0x6db354916a4154c8314398834518828c2),(244,p 0x6db2d4914a41344731439882c518828c2),(487,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step33888 : Forces 14 118 11 [1,4,0,0,3,10,0,7,9,0,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x6db35491aa41524e612728f34618830c2),(666,p 0x36a94a4911ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step64797 : Forces 14 118 12 [1,4,0,0,3,0,10,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step64798 : Forces 14 118 12 [1,4,11,0,3,0,10,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step64799 : Forces 14 118 12 [1,4,0,11,3,0,10,7,9,0,0,6,2] [] Required := by
  refine priced 4999 [(86,p 0x36d9aa48b520528e4c9314418834518828c2),(259,p 0x36d9aa48b520528e4c8314398834518828c2),(172,p 0x1b6cb524529044831439882c518828c2)] ?_
  decide +kernel

theorem step64800 : Forces 14 118 12 [1,4,0,0,3,11,10,7,9,0,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step64801 : Forces 14 118 12 [1,4,0,0,3,0,10,7,9,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step64802 : Forces 14 118 12 [1,4,0,0,3,0,10,7,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step33889 : Forces 14 118 11 [1,4,0,0,3,0,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step64797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64798⟩, step64799⟩, True.intro⟩, step64800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64801⟩, step64802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33890 : Forces 14 118 11 [1,4,0,0,3,0,0,7,9,10,0,6,2] [] Required := by
  refine priced 10001 [(395,p 0x6cd5a86ad235682aa92628f34618830c2),(526,p 0x6cd5a86ad22d682a990628d2c518828c2),(132,p 0x78c63091c318818c2),(131,p 0x3c631818c6)] ?_
  decide +kernel

theorem step33891 : Forces 14 118 11 [1,4,0,0,3,0,0,7,9,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step18033 : Forces 14 118 10 [1,4,0,0,3,0,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step33885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33886⟩, step33887⟩, True.intro⟩, step33888⟩, step33889⟩, True.intro⟩, True.intro⟩, step33890⟩, step33891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33892 : Forces 14 118 11 [1,4,0,0,3,0,0,7,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step64803 : Forces 14 118 12 [1,4,10,0,3,0,0,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step64804 : Forces 14 118 12 [1,4,10,11,3,0,0,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step64805 : Forces 14 118 12 [1,4,10,0,3,11,0,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step111745 : Forces 14 118 13 [1,4,10,0,3,0,11,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111746 : Forces 14 118 13 [1,4,10,12,3,0,11,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step111747 : Forces 14 118 13 [1,4,10,0,3,12,11,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step149890 : Forces 14 118 14 [1,4,10,0,3,0,11,7,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149891 : Forces 14 118 14 [1,4,10,13,3,0,11,7,12,9,0,6,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step185681 : Forces 14 118 18 [1,4,10,0,3,13,11,7,12,9,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185682 : Forces 14 118 18 [1,4,10,17,3,13,11,7,12,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step185683 : Forces 14 118 18 [1,4,10,0,3,13,11,7,12,9,17,6,2] [] Required := by
  refine collision 4 8 9 13 34 ?_
  decide +kernel

theorem step183177 : Forces 14 118 17 [1,4,10,0,3,13,11,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step185681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177509 : Forces 14 118 16 [1,4,10,0,3,13,11,7,12,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step183177
  decide +kernel

theorem step167836 : Forces 14 118 15 [1,4,10,0,3,13,11,7,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step177509
  decide +kernel

theorem step149892 : Forces 14 118 14 [1,4,10,0,3,13,11,7,12,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step167836
  decide +kernel

theorem step149893 : Forces 14 118 14 [1,4,10,0,3,0,11,7,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step111748 : Forces 14 118 13 [1,4,10,0,3,0,11,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step149890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149891⟩, True.intro⟩, step149892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111749 : Forces 14 118 13 [1,4,10,0,3,0,11,7,0,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step64806 : Forces 14 118 12 [1,4,10,0,3,0,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step111745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111746⟩, True.intro⟩, step111747⟩, True.intro⟩, True.intro⟩, step111748⟩, True.intro⟩, step111749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111750 : Forces 14 118 13 [1,4,10,0,3,0,0,7,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step111751 : Forces 14 118 13 [1,4,10,12,3,0,0,7,11,9,0,6,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step111752 : Forces 14 118 13 [1,4,10,0,3,12,0,7,11,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step149894 : Forces 14 118 14 [1,4,10,0,3,0,12,7,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149895 : Forces 14 118 14 [1,4,10,13,3,0,12,7,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step185684 : Forces 14 118 18 [1,4,10,0,3,13,12,7,11,9,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185685 : Forces 14 118 18 [1,4,10,17,3,13,12,7,11,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step185686 : Forces 14 118 18 [1,4,10,0,3,13,12,7,11,9,17,6,2] [] Required := by
  refine collision 5 7 10 13 25 ?_
  decide +kernel

theorem step183178 : Forces 14 118 17 [1,4,10,0,3,13,12,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step185684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177510 : Forces 14 118 16 [1,4,10,0,3,13,12,7,11,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step183178
  decide +kernel

theorem step167837 : Forces 14 118 15 [1,4,10,0,3,13,12,7,11,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step177510
  decide +kernel

theorem step149896 : Forces 14 118 14 [1,4,10,0,3,13,12,7,11,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step167837
  decide +kernel

theorem step149897 : Forces 14 118 14 [1,4,10,0,3,0,12,7,11,9,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step111753 : Forces 14 118 13 [1,4,10,0,3,0,12,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step149894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149895⟩, True.intro⟩, step149896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111754 : Forces 14 118 13 [1,4,10,0,3,0,0,7,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step64807 : Forces 14 118 12 [1,4,10,0,3,0,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step111750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111751⟩, True.intro⟩, step111752⟩, step111753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64808 : Forces 14 118 12 [1,4,10,0,3,0,0,7,0,9,11,6,2] [] Required := by
  refine priced 9997 [(312,p 0xd96941544831468a41852082902),(625,p 0xb94941344831468a41852082902),(1563,p 0x99294113463142108)] ?_
  decide +kernel

theorem step33893 : Forces 14 118 11 [1,4,10,0,3,0,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step64803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64804⟩, True.intro⟩, step64805⟩, step64806⟩, True.intro⟩, step64807⟩, True.intro⟩, step64808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33894 : Forces 14 118 11 [1,4,0,10,3,0,0,7,0,9,0,6,2] [] Required := by
  refine priced 82 [(1,p 0x6cd5a8d9694154c8314418834618830c2),(6,p 0x6cd5a8d9694154c8314398834518828c2),(1,p 0x6cd5a8a949413448314398834518828c2)] ?_
  decide +kernel

theorem step64809 : Forces 14 118 12 [1,4,0,0,3,10,0,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step111755 : Forces 14 118 13 [1,4,11,0,3,10,0,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step111756 : Forces 14 118 13 [1,4,11,12,3,10,0,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step167838 : Forces 14 118 15 [1,4,11,0,3,10,12,7,0,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167839 : Forces 14 118 15 [1,4,11,14,3,10,12,7,0,9,0,6,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step167840 : Forces 14 118 15 [1,4,11,0,3,10,12,7,14,9,0,6,2] [] Required := by
  refine priced 9997 [(714,p 0x1b356a1ab48d5a088c41862083102),(1429,p 0x5ad6)] ?_
  decide +kernel

theorem step167841 : Forces 14 118 15 [1,4,11,0,3,10,12,7,0,9,14,6,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step149898 : Forces 14 118 14 [1,4,11,0,3,10,12,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step167838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167840⟩, True.intro⟩, step167841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111757 : Forces 14 118 13 [1,4,11,0,3,10,12,7,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step149898
  decide +kernel

theorem step111758 : Forces 14 118 13 [1,4,11,0,3,10,0,7,12,9,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab48d5a0b94730a39488c41862083102),(2,p 0x1b356a1ab48d5a0a92730939478c41862083102),(3,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step167842 : Forces 14 118 15 [1,4,11,0,3,10,0,7,0,9,12,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step167843 : Forces 14 118 15 [1,4,11,14,3,10,0,7,0,9,12,6,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step167844 : Forces 14 118 15 [1,4,11,0,3,10,14,7,0,9,12,6,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step167845 : Forces 14 118 15 [1,4,11,0,3,10,0,7,14,9,12,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step149899 : Forces 14 118 14 [1,4,11,0,3,10,0,7,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step167842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167843⟩, True.intro⟩, True.intro⟩, step167844⟩, True.intro⟩, step167845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111759 : Forces 14 118 13 [1,4,11,0,3,10,0,7,0,9,12,6,2] [] Required := by
  refine advance 4 6 ?_ step149899
  decide +kernel

theorem step64810 : Forces 14 118 12 [1,4,11,0,3,10,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step111755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111756⟩, True.intro⟩, True.intro⟩, step111757⟩, True.intro⟩, step111758⟩, True.intro⟩, step111759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64811 : Forces 14 118 12 [1,4,0,11,3,10,0,7,0,9,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad46cb4a0a92730839441c834618830c2),(454,p 0x366ad46cb4a0a92730839439c834518828c2),(455,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step111760 : Forces 14 118 13 [1,4,0,0,3,10,11,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step167846 : Forces 14 118 15 [1,4,12,0,3,10,11,7,0,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167847 : Forces 14 118 15 [1,4,12,14,3,10,11,7,0,9,0,6,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step167848 : Forces 14 118 15 [1,4,12,0,3,10,11,7,14,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step167849 : Forces 14 118 15 [1,4,12,0,3,10,11,7,0,9,14,6,2] [] Required := by
  refine collision 4 8 9 13 31 ?_
  decide +kernel

theorem step149900 : Forces 14 118 14 [1,4,12,0,3,10,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step167846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167848⟩, True.intro⟩, step167849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111761 : Forces 14 118 13 [1,4,12,0,3,10,11,7,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step149900
  decide +kernel

theorem step111762 : Forces 14 118 13 [1,4,0,12,3,10,11,7,0,9,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab51b2d281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step111763 : Forces 14 118 13 [1,4,0,0,3,10,11,7,12,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step111764 : Forces 14 118 13 [1,4,0,0,3,10,11,7,0,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step64812 : Forces 14 118 12 [1,4,0,0,3,10,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step111760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111761⟩, step111762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111763⟩, True.intro⟩, step111764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64813 : Forces 14 118 12 [1,4,0,0,3,10,0,7,11,9,0,6,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435691ab41528e612728f34618830c2),(454,p 0x366ad4356916b41524e610728d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step111765 : Forces 14 118 13 [1,4,0,0,3,10,0,7,0,9,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step111766 : Forces 14 118 13 [1,4,12,0,3,10,0,7,0,9,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step111767 : Forces 14 118 13 [1,4,0,12,3,10,0,7,0,9,11,6,2] [] Required := by
  refine priced 12 [(1,p 0x6cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step111768 : Forces 14 118 13 [1,4,0,0,3,10,12,7,0,9,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step111769 : Forces 14 118 13 [1,4,0,0,3,10,0,7,12,9,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step64814 : Forces 14 118 12 [1,4,0,0,3,10,0,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step111765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111766⟩, step111767⟩, True.intro⟩, True.intro⟩, step111768⟩, True.intro⟩, step111769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33895 : Forces 14 118 11 [1,4,0,0,3,10,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step64809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64810⟩, step64811⟩, True.intro⟩, True.intro⟩, step64812⟩, True.intro⟩, step64813⟩, True.intro⟩, step64814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64815 : Forces 14 118 12 [1,4,0,0,3,0,10,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step111770 : Forces 14 118 13 [1,4,11,0,3,0,10,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111771 : Forces 14 118 13 [1,4,11,12,3,0,10,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step111772 : Forces 14 118 13 [1,4,11,0,3,12,10,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step149901 : Forces 14 118 14 [1,4,11,0,3,0,10,7,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149902 : Forces 14 118 14 [1,4,11,13,3,0,10,7,12,9,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step149903 : Forces 14 118 14 [1,4,11,0,3,13,10,7,12,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step149904 : Forces 14 118 14 [1,4,11,0,3,0,10,7,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step111773 : Forces 14 118 13 [1,4,11,0,3,0,10,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step149901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149902⟩, True.intro⟩, step149903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149905 : Forces 14 118 14 [1,4,11,0,3,0,10,7,0,9,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step149906 : Forces 14 118 14 [1,4,11,13,3,0,10,7,0,9,12,6,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step149907 : Forces 14 118 14 [1,4,11,0,3,13,10,7,0,9,12,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step149908 : Forces 14 118 14 [1,4,11,0,3,0,10,7,13,9,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step111774 : Forces 14 118 13 [1,4,11,0,3,0,10,7,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step149905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149906⟩, True.intro⟩, step149907⟩, True.intro⟩, True.intro⟩, step149908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64816 : Forces 14 118 12 [1,4,11,0,3,0,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step111770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111771⟩, True.intro⟩, step111772⟩, True.intro⟩, True.intro⟩, step111773⟩, True.intro⟩, step111774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64817 : Forces 14 118 12 [1,4,0,11,3,0,10,7,0,9,0,6,2] [] Required := by
  refine priced 49 [(2,p 0x366ad46cb4a0524e4c8314418834518828c2),(2,p 0x366ad46cb4a0524e4c8314398834518828c2),(1,p 0x366ad454a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step111775 : Forces 14 118 13 [1,4,0,0,3,11,10,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step111776 : Forces 14 118 13 [1,4,12,0,3,11,10,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step111777 : Forces 14 118 13 [1,4,0,12,3,11,10,7,0,9,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab51b2d281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step111778 : Forces 14 118 13 [1,4,0,0,3,11,10,7,12,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step111779 : Forces 14 118 13 [1,4,0,0,3,11,10,7,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step64818 : Forces 14 118 12 [1,4,0,0,3,11,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step111775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111776⟩, step111777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111778⟩, True.intro⟩, step111779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64819 : Forces 14 118 12 [1,4,0,0,3,0,10,7,11,9,0,6,2] [] Required := by
  refine priced 9998 [(159,p 0x366ad435691ab40b59ca94629134618830c2),(317,p 0x1b356a1ab48b5a0992628f34518828c2),(159,p 0x1b356a1ab48b5a0992628d2c518828c2),(317,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step64820 : Forces 14 118 12 [1,4,0,0,3,0,10,7,0,9,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step33896 : Forces 14 118 11 [1,4,0,0,3,0,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step64815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64816⟩, step64817⟩, True.intro⟩, step64818⟩, True.intro⟩, True.intro⟩, step64819⟩, True.intro⟩, step64820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33897 : Forces 14 118 11 [1,4,0,0,3,0,0,7,10,9,0,6,2] [] Required := by
  refine priced 10001 [(395,p 0x6cd5a86ad235682aa92628f34618830c2),(526,p 0x6cd5a86ad22d682a990628d2c518828c2),(132,p 0x78c63091c318818c2),(131,p 0x3c631818c6)] ?_
  decide +kernel

theorem step64821 : Forces 14 118 12 [1,4,0,0,3,0,0,7,0,9,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step64822 : Forces 14 118 12 [1,4,11,0,3,0,0,7,0,9,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step64823 : Forces 14 118 12 [1,4,0,11,3,0,0,7,0,9,10,6,2] [] Required := by
  refine priced 9 [(1,p 0xd96941344831441882c518828c2)] ?_
  decide +kernel

theorem step111780 : Forces 14 118 13 [1,4,0,0,3,11,0,7,0,9,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step111781 : Forces 14 118 13 [1,4,12,0,3,11,0,7,0,9,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step111782 : Forces 14 118 13 [1,4,0,12,3,11,0,7,0,9,10,6,2] [] Required := by
  refine priced 10000 [(500,p 0x6cd4a0a92730939441c834618830c2),(333,p 0x5ca4a0990730839439c82c518828c2),(334,p 0x2a4a5044739839ca1c318818c2)] ?_
  decide +kernel

theorem step111783 : Forces 14 118 13 [1,4,0,0,3,11,12,7,0,9,10,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step111784 : Forces 14 118 13 [1,4,0,0,3,11,0,7,12,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step64824 : Forces 14 118 12 [1,4,0,0,3,11,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step111780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111781⟩, step111782⟩, True.intro⟩, True.intro⟩, step111783⟩, True.intro⟩, step111784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64825 : Forces 14 118 12 [1,4,0,0,3,0,11,7,0,9,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step64826 : Forces 14 118 12 [1,4,0,0,3,0,0,7,11,9,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step33898 : Forces 14 118 11 [1,4,0,0,3,0,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step64821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64822⟩, step64823⟩, True.intro⟩, step64824⟩, step64825⟩, True.intro⟩, step64826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18034 : Forces 14 118 10 [1,4,0,0,3,0,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step33892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33893⟩, step33894⟩, True.intro⟩, step33895⟩, step33896⟩, True.intro⟩, step33897⟩, True.intro⟩, step33898⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
