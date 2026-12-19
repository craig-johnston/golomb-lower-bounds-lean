import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33934 : Forces 14 118 11 [1,4,0,0,3,9,0,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step33935 : Forces 14 118 11 [1,4,10,0,3,9,0,0,0,7,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x6cd5a8daea92730839478c41862083102),(1539,p 0xb5ac9a239ce),(769,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step33936 : Forces 14 118 11 [1,4,0,10,3,9,0,0,0,7,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8daea92730839441c834518828c2),(527,p 0x6cd5a8daa990730839439c82c518828c2)] ?_
  decide +kernel

theorem step64887 : Forces 14 118 12 [1,4,0,0,3,9,10,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step64888 : Forces 14 118 12 [1,4,11,0,3,9,10,0,0,7,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0x366ad46d5290712830841478c41862083102),(357,p 0xd96b51544841c2908),(2143,p 0x2d6b264210),(715,p 0x4210)] ?_
  decide +kernel

theorem step64889 : Forces 14 118 12 [1,4,0,11,3,9,10,0,0,7,0,6,2] [] Required := by
  refine priced 10001 [(248,p 0x1b356a36c9483894184a0a34618828c2),(249,p 0x1b356a36b9483894184a0a2c518828c2),(404,p 0x1b356a2ea928388418420a2c518828c2),(31,p 0x6cd5a8aaa420e1c318818c2),(31,p 0x6cc5a8aa6420e1c318818c2),(341,p 0x6cb5a8aa6420e1c318818c2),(62,p 0x6cb5a89a6420e1c318818c2),(32,p 0x4210)] ?_
  decide +kernel

theorem step149913 : Forces 14 118 14 [1,4,0,0,3,9,10,11,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step167850 : Forces 14 118 15 [1,4,13,0,3,9,10,11,0,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167851 : Forces 14 118 15 [1,4,13,14,3,9,10,11,0,7,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step167852 : Forces 14 118 15 [1,4,13,0,3,9,10,11,14,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step167853 : Forces 14 118 15 [1,4,13,0,3,9,10,11,0,7,14,6,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step149914 : Forces 14 118 14 [1,4,13,0,3,9,10,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step167850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167852⟩, True.intro⟩, step167853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149915 : Forces 14 118 14 [1,4,0,13,3,9,10,11,0,7,0,6,2] [] Required := by
  refine priced 10000 [(248,p 0xd9ab51b31281493894984a4a34618828c2),(249,p 0xd9ab51b2d281493894984a4a2c518828c2),(404,p 0x366ad45ca4a04a4e2c518828c2),(31,p 0x1b356a2a52501c318818c2),(31,p 0x1b316a2a4a501c318818c2),(341,p 0x1b2d6a2a4a501c318818c2),(62,p 0x1b2d6a264a501c318818c2)] ?_
  decide +kernel

theorem step149916 : Forces 14 118 14 [1,4,0,0,3,9,10,11,13,7,0,6,2] [] Required := by
  refine priced 10002 [(682,p 0x6cd5a86ad2356816b39134618830c2),(227,p 0xd98b50b1c318818c2)] ?_
  decide +kernel

theorem step149917 : Forces 14 118 14 [1,4,0,0,3,9,10,11,0,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step111850 : Forces 14 118 13 [1,4,0,0,3,9,10,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step149913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149914⟩, step149915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149916⟩, True.intro⟩, step149917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64890 : Forces 14 118 12 [1,4,0,0,3,9,10,11,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step111850
  decide +kernel

theorem step64891 : Forces 14 118 12 [1,4,0,0,3,9,10,0,11,7,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x366ad435692e520e290612828f34618830c2),(357,p 0x366ad435692e520e250610828f34518828c2),(715,p 0x6cb5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step64892 : Forces 14 118 12 [1,4,0,0,3,9,10,0,0,7,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step33937 : Forces 14 118 11 [1,4,0,0,3,9,10,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step64887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64888⟩, step64889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64890⟩, step64891⟩, True.intro⟩, step64892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64893 : Forces 14 118 12 [1,4,0,0,3,9,0,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step149918 : Forces 14 118 14 [1,4,11,0,3,9,0,10,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step149919 : Forces 14 118 14 [1,4,11,13,3,9,0,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step167854 : Forces 14 118 15 [1,4,11,0,3,9,13,10,0,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167855 : Forces 14 118 15 [1,4,11,14,3,9,13,10,0,7,0,6,2] [] Required := by
  refine collision 1 5 5 8 32 ?_
  decide +kernel

theorem step167856 : Forces 14 118 15 [1,4,11,0,3,9,13,10,14,7,0,6,2] [] Required := by
  refine priced 9997 [(769,p 0x1b356a1ab48b5a078c41862083102),(1539,p 0x5ad6)] ?_
  decide +kernel

theorem step167857 : Forces 14 118 15 [1,4,11,0,3,9,13,10,0,7,14,6,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step149920 : Forces 14 118 14 [1,4,11,0,3,9,13,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step167854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167856⟩, True.intro⟩, step167857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149921 : Forces 14 118 14 [1,4,11,0,3,9,0,10,13,7,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step167858 : Forces 14 118 15 [1,4,11,0,3,9,0,10,0,7,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step167859 : Forces 14 118 15 [1,4,11,14,3,9,0,10,0,7,13,6,2] [] Required := by
  refine collision 2 5 9 13 28 ?_
  decide +kernel

theorem step167860 : Forces 14 118 15 [1,4,11,0,3,9,14,10,0,7,13,6,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step167861 : Forces 14 118 15 [1,4,11,0,3,9,0,10,14,7,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step149922 : Forces 14 118 14 [1,4,11,0,3,9,0,10,0,7,13,6,2] [] Required := by
  refine splitGap ?_ step167858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167859⟩, True.intro⟩, True.intro⟩, step167860⟩, True.intro⟩, step167861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111851 : Forces 14 118 13 [1,4,11,0,3,9,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step149918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149919⟩, True.intro⟩, True.intro⟩, step149920⟩, True.intro⟩, step149921⟩, True.intro⟩, step149922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64894 : Forces 14 118 12 [1,4,11,0,3,9,0,10,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step111851
  decide +kernel

theorem step64895 : Forces 14 118 12 [1,4,0,11,3,9,0,10,0,7,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad46cb4a0a92730839441c834618830c2),(454,p 0x366ad46cb4a0a92730839439c834518828c2),(455,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step149923 : Forces 14 118 14 [1,4,0,0,3,9,11,10,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step167862 : Forces 14 118 15 [1,4,13,0,3,9,11,10,0,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167863 : Forces 14 118 15 [1,4,13,14,3,9,11,10,0,7,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step167864 : Forces 14 118 15 [1,4,13,0,3,9,11,10,14,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step167865 : Forces 14 118 15 [1,4,13,0,3,9,11,10,0,7,14,6,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step149924 : Forces 14 118 14 [1,4,13,0,3,9,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step167862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167864⟩, True.intro⟩, step167865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149925 : Forces 14 118 14 [1,4,0,13,3,9,11,10,0,7,0,6,2] [] Required := by
  refine priced 9998 [(61,p 0xd9ab51b35281493894984a4a34518828c2),(484,p 0xd9ab51b2d281493894984a4a34518828c2),(364,p 0x366ad45ca4a04a4e2c518828c2),(303,p 0x1b316a2a4a501c318818c2),(121,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149926 : Forces 14 118 14 [1,4,0,0,3,9,11,10,13,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step149927 : Forces 14 118 14 [1,4,0,0,3,9,11,10,0,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step111852 : Forces 14 118 13 [1,4,0,0,3,9,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step149923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149924⟩, step149925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149926⟩, True.intro⟩, step149927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64896 : Forces 14 118 12 [1,4,0,0,3,9,11,10,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step111852
  decide +kernel

theorem step64897 : Forces 14 118 12 [1,4,0,0,3,9,0,10,11,7,0,6,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435691ab41528e612728f34618830c2),(454,p 0x366ad4356916b41524e610728d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step64898 : Forces 14 118 12 [1,4,0,0,3,9,0,10,0,7,11,6,2] [] Required := by
  refine priced 9999 [(357,p 0xd9a941524e612729134618830c2),(238,p 0xb94941320e610728d2c518828c2),(476,p 0xa9294111ce60e728d1c318818c2),(715,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step33938 : Forces 14 118 11 [1,4,0,0,3,9,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step64893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64894⟩, step64895⟩, True.intro⟩, True.intro⟩, step64896⟩, True.intro⟩, step64897⟩, True.intro⟩, step64898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33939 : Forces 14 118 11 [1,4,0,0,3,9,0,0,10,7,0,6,2] [] Required := by
  refine priced 10002 [(439,p 0x6cd5a86ad265528e612728f34618830c2),(263,p 0x6cd5a86ad25d524e612728f34618830c2),(131,p 0x6cd5a85ad24d11ce60e728b1c318818c2),(307,p 0x3662d44d11ce60e728b1c318818c2),(88,p 0x2d6b2239ce1c318818c2)] ?_
  decide +kernel

theorem step33940 : Forces 14 118 11 [1,4,0,0,3,9,0,0,0,7,10,6,2] [] Required := by
  refine priced 3 [(1,p 0xaa688e730d1c318818c2)] ?_
  decide +kernel

theorem step18047 : Forces 14 118 10 [1,4,0,0,3,9,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step33934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33935⟩, step33936⟩, True.intro⟩, True.intro⟩, step33937⟩, step33938⟩, step33939⟩, True.intro⟩, step33940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33941 : Forces 14 118 11 [1,4,0,0,3,0,9,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step64899 : Forces 14 118 12 [1,4,10,0,3,0,9,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step64900 : Forces 14 118 12 [1,4,10,11,3,0,9,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step64901 : Forces 14 118 12 [1,4,10,0,3,11,9,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step111853 : Forces 14 118 13 [1,4,10,0,3,0,9,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111854 : Forces 14 118 13 [1,4,10,12,3,0,9,11,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step111855 : Forces 14 118 13 [1,4,10,0,3,12,9,11,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step149928 : Forces 14 118 14 [1,4,10,0,3,0,9,11,12,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149929 : Forces 14 118 14 [1,4,10,13,3,0,9,11,12,7,0,6,2] [] Required := by
  refine collision 1 5 7 10 30 ?_
  decide +kernel

theorem step185687 : Forces 14 118 18 [1,4,10,0,3,13,9,11,12,7,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185688 : Forces 14 118 18 [1,4,10,17,3,13,9,11,12,7,0,6,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step185689 : Forces 14 118 18 [1,4,10,0,3,13,9,11,12,7,17,6,2] [] Required := by
  refine collision 4 7 10 13 25 ?_
  decide +kernel

theorem step183179 : Forces 14 118 17 [1,4,10,0,3,13,9,11,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step185687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177511 : Forces 14 118 16 [1,4,10,0,3,13,9,11,12,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step183179
  decide +kernel

theorem step167866 : Forces 14 118 15 [1,4,10,0,3,13,9,11,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step177511
  decide +kernel

theorem step149930 : Forces 14 118 14 [1,4,10,0,3,13,9,11,12,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step167866
  decide +kernel

theorem step149931 : Forces 14 118 14 [1,4,10,0,3,0,9,11,12,7,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step111856 : Forces 14 118 13 [1,4,10,0,3,0,9,11,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step149928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149929⟩, True.intro⟩, step149930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111857 : Forces 14 118 13 [1,4,10,0,3,0,9,11,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step64902 : Forces 14 118 12 [1,4,10,0,3,0,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step111853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111854⟩, True.intro⟩, step111855⟩, True.intro⟩, True.intro⟩, step111856⟩, True.intro⟩, step111857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111858 : Forces 14 118 13 [1,4,10,0,3,0,9,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step111859 : Forces 14 118 13 [1,4,10,12,3,0,9,0,11,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step111860 : Forces 14 118 13 [1,4,10,0,3,12,9,0,11,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step149932 : Forces 14 118 14 [1,4,10,0,3,0,9,12,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149933 : Forces 14 118 14 [1,4,10,13,3,0,9,12,11,7,0,6,2] [] Required := by
  refine collision 1 5 7 10 30 ?_
  decide +kernel

theorem step185690 : Forces 14 118 18 [1,4,10,0,3,13,9,12,11,7,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185691 : Forces 14 118 18 [1,4,10,17,3,13,9,12,11,7,0,6,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step185692 : Forces 14 118 18 [1,4,10,0,3,13,9,12,11,7,17,6,2] [] Required := by
  refine collision 4 7 10 13 25 ?_
  decide +kernel

theorem step183180 : Forces 14 118 17 [1,4,10,0,3,13,9,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step185690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177512 : Forces 14 118 16 [1,4,10,0,3,13,9,12,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step183180
  decide +kernel

theorem step167867 : Forces 14 118 15 [1,4,10,0,3,13,9,12,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step177512
  decide +kernel

theorem step149934 : Forces 14 118 14 [1,4,10,0,3,13,9,12,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step167867
  decide +kernel

theorem step149935 : Forces 14 118 14 [1,4,10,0,3,0,9,12,11,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step111861 : Forces 14 118 13 [1,4,10,0,3,0,9,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step149932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149933⟩, True.intro⟩, step149934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111862 : Forces 14 118 13 [1,4,10,0,3,0,9,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step64903 : Forces 14 118 12 [1,4,10,0,3,0,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step111858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111859⟩, True.intro⟩, step111860⟩, True.intro⟩, step111861⟩, True.intro⟩, True.intro⟩, step111862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64904 : Forces 14 118 12 [1,4,10,0,3,0,9,0,0,7,11,6,2] [] Required := by
  refine priced 9998 [(351,p 0xdae520e44831478a41852082902),(175,p 0xdae520e44831468a41852082902),(351,p 0xbaa4a0e44831468a41852082902),(877,p 0xaa6420e3c73142908)] ?_
  decide +kernel

theorem step33942 : Forces 14 118 11 [1,4,10,0,3,0,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step64899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64900⟩, True.intro⟩, step64901⟩, True.intro⟩, step64902⟩, step64903⟩, True.intro⟩, step64904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33943 : Forces 14 118 11 [1,4,0,10,3,0,9,0,0,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step64905 : Forces 14 118 12 [1,4,0,0,3,10,9,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step111863 : Forces 14 118 13 [1,4,11,0,3,10,9,0,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step111864 : Forces 14 118 13 [1,4,11,12,3,10,9,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step167868 : Forces 14 118 15 [1,4,11,0,3,10,9,12,0,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167869 : Forces 14 118 15 [1,4,11,14,3,10,9,12,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step167870 : Forces 14 118 15 [1,4,11,0,3,10,9,12,14,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step167871 : Forces 14 118 15 [1,4,11,0,3,10,9,12,0,7,14,6,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step149936 : Forces 14 118 14 [1,4,11,0,3,10,9,12,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step167868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167870⟩, True.intro⟩, step167871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111865 : Forces 14 118 13 [1,4,11,0,3,10,9,12,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step149936
  decide +kernel

theorem step111866 : Forces 14 118 13 [1,4,11,0,3,10,9,0,12,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step111867 : Forces 14 118 13 [1,4,11,0,3,10,9,0,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step64906 : Forces 14 118 12 [1,4,11,0,3,10,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step111863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111865⟩, step111866⟩, True.intro⟩, step111867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64907 : Forces 14 118 12 [1,4,0,11,3,10,9,0,0,7,0,6,2] [] Required := by
  refine priced 9998 [(61,p 0x1b356a36d9483894184a0a34518828c2),(484,p 0x1b356a36b9483894184a0a34518828c2),(364,p 0x1b356a2ea928388418420a2c518828c2),(303,p 0x6cc5a8aa6420e1c318818c2),(121,p 0xd5ac9a6420e1c318818c2),(61,p 0x4210)] ?_
  decide +kernel

theorem step111868 : Forces 14 118 13 [1,4,0,0,3,10,9,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step167872 : Forces 14 118 15 [1,4,12,0,3,10,9,11,0,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167873 : Forces 14 118 15 [1,4,12,14,3,10,9,11,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step177513 : Forces 14 118 16 [1,4,12,0,3,10,9,11,14,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step177514 : Forces 14 118 16 [1,4,12,15,3,10,9,11,14,7,0,6,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step177515 : Forces 14 118 16 [1,4,12,0,3,10,9,11,14,7,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step167874 : Forces 14 118 15 [1,4,12,0,3,10,9,11,14,7,0,6,2] [] Required := by
  refine splitGap ?_ step177513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167875 : Forces 14 118 15 [1,4,12,0,3,10,9,11,0,7,14,6,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step149937 : Forces 14 118 14 [1,4,12,0,3,10,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step167872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167874⟩, True.intro⟩, step167875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111869 : Forces 14 118 13 [1,4,12,0,3,10,9,11,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step149937
  decide +kernel

theorem step111870 : Forces 14 118 13 [1,4,0,12,3,10,9,11,0,7,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab51b2d281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step111871 : Forces 14 118 13 [1,4,0,0,3,10,9,11,12,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step111872 : Forces 14 118 13 [1,4,0,0,3,10,9,11,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step64908 : Forces 14 118 12 [1,4,0,0,3,10,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step111868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111869⟩, step111870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111871⟩, True.intro⟩, step111872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111873 : Forces 14 118 13 [1,4,0,0,3,10,9,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step167876 : Forces 14 118 15 [1,4,12,0,3,10,9,0,11,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step167877 : Forces 14 118 15 [1,4,12,14,3,10,9,0,11,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step167878 : Forces 14 118 15 [1,4,12,0,3,10,9,14,11,7,0,6,2] [] Required := by
  refine priced 9999 [(625,p 0x1b356a1ab48b5a078c41862083102),(937,p 0x6cb5a82908)] ?_
  decide +kernel

theorem step167879 : Forces 14 118 15 [1,4,12,0,3,10,9,0,11,7,14,6,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step149938 : Forces 14 118 14 [1,4,12,0,3,10,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step167876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167878⟩, True.intro⟩, True.intro⟩, step167879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111874 : Forces 14 118 13 [1,4,12,0,3,10,9,0,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step149938
  decide +kernel

theorem step111875 : Forces 14 118 13 [1,4,0,12,3,10,9,0,11,7,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step111876 : Forces 14 118 13 [1,4,0,0,3,10,9,12,11,7,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x6cd5a86ad2356816b38f34618830c2),(416,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step111877 : Forces 14 118 13 [1,4,0,0,3,10,9,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step64909 : Forces 14 118 12 [1,4,0,0,3,10,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step111873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111874⟩, step111875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111876⟩, True.intro⟩, True.intro⟩, step111877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64910 : Forces 14 118 12 [1,4,0,0,3,10,9,0,0,7,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step33944 : Forces 14 118 11 [1,4,0,0,3,10,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step64905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64906⟩, step64907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64908⟩, step64909⟩, True.intro⟩, step64910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64911 : Forces 14 118 12 [1,4,0,0,3,0,9,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step111878 : Forces 14 118 13 [1,4,11,0,3,0,9,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111879 : Forces 14 118 13 [1,4,11,12,3,0,9,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step111880 : Forces 14 118 13 [1,4,11,0,3,12,9,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step111881 : Forces 14 118 13 [1,4,11,0,3,0,9,10,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step111882 : Forces 14 118 13 [1,4,11,0,3,0,9,10,0,7,12,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step64912 : Forces 14 118 12 [1,4,11,0,3,0,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step111878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111879⟩, True.intro⟩, step111880⟩, True.intro⟩, True.intro⟩, step111881⟩, True.intro⟩, step111882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64913 : Forces 14 118 12 [1,4,0,11,3,0,9,10,0,7,0,6,2] [] Required := by
  refine priced 49 [(2,p 0x366ad46cb4a0524e4c8314418834518828c2),(2,p 0x366ad46cb4a0524e4c8314398834518828c2),(1,p 0x366ad454a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step111883 : Forces 14 118 13 [1,4,0,0,3,11,9,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step149939 : Forces 14 118 14 [1,4,12,0,3,11,9,10,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149940 : Forces 14 118 14 [1,4,12,13,3,11,9,10,0,7,0,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step149941 : Forces 14 118 14 [1,4,12,0,3,11,9,10,13,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step149942 : Forces 14 118 14 [1,4,12,0,3,11,9,10,0,7,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step111884 : Forces 14 118 13 [1,4,12,0,3,11,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step149939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149941⟩, True.intro⟩, step149942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111885 : Forces 14 118 13 [1,4,0,12,3,11,9,10,0,7,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab51b2d281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step111886 : Forces 14 118 13 [1,4,0,0,3,11,9,10,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step111887 : Forces 14 118 13 [1,4,0,0,3,11,9,10,0,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step64914 : Forces 14 118 12 [1,4,0,0,3,11,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step111883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111884⟩, step111885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111886⟩, True.intro⟩, step111887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64915 : Forces 14 118 12 [1,4,0,0,3,0,9,10,11,7,0,6,2] [] Required := by
  refine priced 9998 [(159,p 0x366ad435691ab40b59ca94629134618830c2),(317,p 0x1b356a1ab48b5a0992628f34518828c2),(159,p 0x1b356a1ab48b5a0992628d2c518828c2),(317,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step64916 : Forces 14 118 12 [1,4,0,0,3,0,9,10,0,7,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step33945 : Forces 14 118 11 [1,4,0,0,3,0,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step64911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64912⟩, step64913⟩, True.intro⟩, step64914⟩, True.intro⟩, True.intro⟩, step64915⟩, True.intro⟩, step64916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64917 : Forces 14 118 12 [1,4,0,0,3,0,9,0,10,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step111888 : Forces 14 118 13 [1,4,11,0,3,0,9,0,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step111889 : Forces 14 118 13 [1,4,11,12,3,0,9,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step111890 : Forces 14 118 13 [1,4,11,0,3,12,9,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step111891 : Forces 14 118 13 [1,4,11,0,3,0,9,12,10,7,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step111892 : Forces 14 118 13 [1,4,11,0,3,0,9,0,10,7,12,6,2] [] Required := by
  refine priced 9998 [(833,p 0x2a520e44831468a41852082902),(417,p 0x26420e3c73142908),(417,p 0x26420e3c63142908),(416,p 0x22420e3c63142908)] ?_
  decide +kernel

theorem step64918 : Forces 14 118 12 [1,4,11,0,3,0,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step111888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111889⟩, True.intro⟩, step111890⟩, True.intro⟩, step111891⟩, True.intro⟩, True.intro⟩, step111892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64919 : Forces 14 118 12 [1,4,0,11,3,0,9,0,10,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step111893 : Forces 14 118 13 [1,4,0,0,3,11,9,0,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step111894 : Forces 14 118 13 [1,4,12,0,3,11,9,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step111895 : Forces 14 118 13 [1,4,0,12,3,11,9,0,10,7,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step111896 : Forces 14 118 13 [1,4,0,0,3,11,9,12,10,7,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x6cd5a86ad2356816b38f34618830c2),(416,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step111897 : Forces 14 118 13 [1,4,0,0,3,11,9,0,10,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step64920 : Forces 14 118 12 [1,4,0,0,3,11,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step111893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111894⟩, step111895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111896⟩, True.intro⟩, True.intro⟩, step111897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64921 : Forces 14 118 12 [1,4,0,0,3,0,9,11,10,7,0,6,2] [] Required := by
  refine priced 9998 [(159,p 0x366ad435691ab40b59ca94629134618830c2),(317,p 0x1b356a1ab48b5a0992628f34518828c2),(159,p 0x1b356a1ab48b5a0992628d2c518828c2),(317,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step64922 : Forces 14 118 12 [1,4,0,0,3,0,9,0,10,7,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step33946 : Forces 14 118 11 [1,4,0,0,3,0,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step64917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64918⟩, step64919⟩, True.intro⟩, step64920⟩, True.intro⟩, step64921⟩, True.intro⟩, True.intro⟩, step64922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33947 : Forces 14 118 11 [1,4,0,0,3,0,9,0,0,7,10,6,2] [] Required := by
  refine priced 10000 [(625,p 0x1b5ca41c890628f2c518828c2),(208,p 0x1754941c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step18048 : Forces 14 118 10 [1,4,0,0,3,0,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step33941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33942⟩, step33943⟩, True.intro⟩, step33944⟩, True.intro⟩, step33945⟩, step33946⟩, True.intro⟩, step33947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33948 : Forces 14 118 11 [1,4,0,0,3,0,0,9,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step64923 : Forces 14 118 12 [1,4,10,0,3,0,0,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step64924 : Forces 14 118 12 [1,4,10,11,3,0,0,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step64925 : Forces 14 118 12 [1,4,10,0,3,11,0,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step111898 : Forces 14 118 13 [1,4,10,0,3,0,11,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111899 : Forces 14 118 13 [1,4,10,12,3,0,11,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step111900 : Forces 14 118 13 [1,4,10,0,3,12,11,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step149943 : Forces 14 118 14 [1,4,10,0,3,0,11,9,12,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149944 : Forces 14 118 14 [1,4,10,13,3,0,11,9,12,7,0,6,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step185693 : Forces 14 118 18 [1,4,10,0,3,13,11,9,12,7,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185694 : Forces 14 118 18 [1,4,10,17,3,13,11,9,12,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step185695 : Forces 14 118 18 [1,4,10,0,3,13,11,9,12,7,17,6,2] [] Required := by
  refine collision 6 9 9 13 32 ?_
  decide +kernel

theorem step183181 : Forces 14 118 17 [1,4,10,0,3,13,11,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step185693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177516 : Forces 14 118 16 [1,4,10,0,3,13,11,9,12,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step183181
  decide +kernel

theorem step167880 : Forces 14 118 15 [1,4,10,0,3,13,11,9,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step177516
  decide +kernel

theorem step149945 : Forces 14 118 14 [1,4,10,0,3,13,11,9,12,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step167880
  decide +kernel

theorem step149946 : Forces 14 118 14 [1,4,10,0,3,0,11,9,12,7,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step111901 : Forces 14 118 13 [1,4,10,0,3,0,11,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step149943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149944⟩, True.intro⟩, step149945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111902 : Forces 14 118 13 [1,4,10,0,3,0,11,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step64926 : Forces 14 118 12 [1,4,10,0,3,0,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step111898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111899⟩, True.intro⟩, step111900⟩, True.intro⟩, True.intro⟩, step111901⟩, True.intro⟩, step111902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64927 : Forces 14 118 12 [1,4,10,0,3,0,0,9,11,7,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x366ad435691ab41554931478c41862083102),(454,p 0x366ad4356916b4154c831468a41852082902)] ?_
  decide +kernel

theorem step64928 : Forces 14 118 12 [1,4,10,0,3,0,0,9,0,7,11,6,2] [] Required := by
  refine priced 9998 [(571,p 0xd96941544831468c41852082902),(286,p 0xb94941344831468a41852082902),(857,p 0xa9294113c73142908)] ?_
  decide +kernel

theorem step33949 : Forces 14 118 11 [1,4,10,0,3,0,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step64923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64924⟩, True.intro⟩, step64925⟩, step64926⟩, True.intro⟩, step64927⟩, True.intro⟩, step64928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33950 : Forces 14 118 11 [1,4,0,10,3,0,0,9,0,7,0,6,2] [] Required := by
  refine priced 82 [(1,p 0x6cd5a8d9694154c8314418834618830c2),(6,p 0x6cd5a8d9694154c8314398834518828c2),(1,p 0x6cd5a8a949413448314398834518828c2)] ?_
  decide +kernel

theorem step64929 : Forces 14 118 12 [1,4,0,0,3,10,0,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step111903 : Forces 14 118 13 [1,4,11,0,3,10,0,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step111904 : Forces 14 118 13 [1,4,11,12,3,10,0,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step167881 : Forces 14 118 15 [1,4,11,0,3,10,12,9,0,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167882 : Forces 14 118 15 [1,4,11,14,3,10,12,9,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step167883 : Forces 14 118 15 [1,4,11,0,3,10,12,9,14,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step167884 : Forces 14 118 15 [1,4,11,0,3,10,12,9,0,7,14,6,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step149947 : Forces 14 118 14 [1,4,11,0,3,10,12,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step167881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167883⟩, True.intro⟩, step167884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111905 : Forces 14 118 13 [1,4,11,0,3,10,12,9,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step149947
  decide +kernel

theorem step111906 : Forces 14 118 13 [1,4,11,0,3,10,0,9,12,7,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab48d5a0b94730a39488c41862083102),(2,p 0x1b356a1ab48d5a0a92730939478c41862083102),(3,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step111907 : Forces 14 118 13 [1,4,11,0,3,10,0,9,0,7,12,6,2] [] Required := by
  refine priced 16 [(1,p 0x64a4a0990730839468c41852082902),(3,p 0x2a4a504473982908)] ?_
  decide +kernel

theorem step64930 : Forces 14 118 12 [1,4,11,0,3,10,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step111903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111904⟩, True.intro⟩, True.intro⟩, step111905⟩, True.intro⟩, step111906⟩, True.intro⟩, step111907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64931 : Forces 14 118 12 [1,4,0,11,3,10,0,9,0,7,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad46cb4a0a92730839441c834618830c2),(454,p 0x366ad46cb4a0a92730839439c834518828c2),(455,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step111908 : Forces 14 118 13 [1,4,0,0,3,10,11,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step167885 : Forces 14 118 15 [1,4,12,0,3,10,11,9,0,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167886 : Forces 14 118 15 [1,4,12,14,3,10,11,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step167887 : Forces 14 118 15 [1,4,12,0,3,10,11,9,14,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step167888 : Forces 14 118 15 [1,4,12,0,3,10,11,9,0,7,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step149948 : Forces 14 118 14 [1,4,12,0,3,10,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step167885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167887⟩, True.intro⟩, step167888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111909 : Forces 14 118 13 [1,4,12,0,3,10,11,9,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step149948
  decide +kernel

theorem step111910 : Forces 14 118 13 [1,4,0,12,3,10,11,9,0,7,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab51b2d281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step111911 : Forces 14 118 13 [1,4,0,0,3,10,11,9,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step111912 : Forces 14 118 13 [1,4,0,0,3,10,11,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step64932 : Forces 14 118 12 [1,4,0,0,3,10,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step111908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111909⟩, step111910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111911⟩, True.intro⟩, step111912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64933 : Forces 14 118 12 [1,4,0,0,3,10,0,9,11,7,0,6,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435691ab41528e612728f34618830c2),(454,p 0x366ad4356916b41524e610728d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step64934 : Forces 14 118 12 [1,4,0,0,3,10,0,9,0,7,11,6,2] [] Required := by
  refine priced 9999 [(357,p 0xd9a941524e612729134618830c2),(238,p 0xb94941320e610728d2c518828c2),(476,p 0xa9294111ce60e728d1c318818c2),(715,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step33951 : Forces 14 118 11 [1,4,0,0,3,10,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step64929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64930⟩, step64931⟩, True.intro⟩, True.intro⟩, step64932⟩, True.intro⟩, step64933⟩, True.intro⟩, step64934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64935 : Forces 14 118 12 [1,4,0,0,3,0,10,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step111913 : Forces 14 118 13 [1,4,11,0,3,0,10,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111914 : Forces 14 118 13 [1,4,11,12,3,0,10,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step111915 : Forces 14 118 13 [1,4,11,0,3,12,10,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step111916 : Forces 14 118 13 [1,4,11,0,3,0,10,9,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step111917 : Forces 14 118 13 [1,4,11,0,3,0,10,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step64936 : Forces 14 118 12 [1,4,11,0,3,0,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step111913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111914⟩, True.intro⟩, step111915⟩, True.intro⟩, True.intro⟩, step111916⟩, True.intro⟩, step111917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64937 : Forces 14 118 12 [1,4,0,11,3,0,10,9,0,7,0,6,2] [] Required := by
  refine priced 49 [(2,p 0x366ad46cb4a0524e4c8314418834518828c2),(2,p 0x366ad46cb4a0524e4c8314398834518828c2),(1,p 0x366ad454a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step111918 : Forces 14 118 13 [1,4,0,0,3,11,10,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step149949 : Forces 14 118 14 [1,4,12,0,3,11,10,9,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149950 : Forces 14 118 14 [1,4,12,13,3,11,10,9,0,7,0,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step149951 : Forces 14 118 14 [1,4,12,0,3,11,10,9,13,7,0,6,2] [] Required := by
  refine priced 10002 [(682,p 0x366ad435691ab40b59c88c41862083102),(227,p 0x6cc5a82908)] ?_
  decide +kernel

theorem step149952 : Forces 14 118 14 [1,4,12,0,3,11,10,9,0,7,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step111919 : Forces 14 118 13 [1,4,12,0,3,11,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step149949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149951⟩, True.intro⟩, step149952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111920 : Forces 14 118 13 [1,4,0,12,3,11,10,9,0,7,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab51b2d281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step111921 : Forces 14 118 13 [1,4,0,0,3,11,10,9,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step111922 : Forces 14 118 13 [1,4,0,0,3,11,10,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step64938 : Forces 14 118 12 [1,4,0,0,3,11,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step111918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111919⟩, step111920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111921⟩, True.intro⟩, step111922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64939 : Forces 14 118 12 [1,4,0,0,3,0,10,9,11,7,0,6,2] [] Required := by
  refine priced 9998 [(159,p 0x366ad435691ab40b59ca94629134618830c2),(317,p 0x1b356a1ab48b5a0992628f34518828c2),(159,p 0x1b356a1ab48b5a0992628d2c518828c2),(317,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step64940 : Forces 14 118 12 [1,4,0,0,3,0,10,9,0,7,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step33952 : Forces 14 118 11 [1,4,0,0,3,0,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step64935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64936⟩, step64937⟩, True.intro⟩, step64938⟩, True.intro⟩, True.intro⟩, step64939⟩, True.intro⟩, step64940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33953 : Forces 14 118 11 [1,4,0,0,3,0,0,9,10,7,0,6,2] [] Required := by
  refine priced 10001 [(395,p 0x6cd5a86ad235682aa92628f34618830c2),(526,p 0x6cd5a86ad22d682a990628d2c518828c2),(132,p 0x78c63091c318818c2),(131,p 0x3c631818c6)] ?_
  decide +kernel

theorem step33954 : Forces 14 118 11 [1,4,0,0,3,0,0,9,0,7,10,6,2] [] Required := by
  refine priced 10003 [(667,p 0x1b2d2826890628f2c518828c2),(1333,p 0x1525282278c628b1c318818c2),(667,p 0x3c63182108)] ?_
  decide +kernel

theorem step18049 : Forces 14 118 10 [1,4,0,0,3,0,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step33948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33949⟩, step33950⟩, True.intro⟩, step33951⟩, step33952⟩, True.intro⟩, step33953⟩, True.intro⟩, step33954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18050 : Forces 14 118 10 [1,4,0,0,3,0,0,0,9,7,0,6,2] [] Required := by
  refine priced 10003 [(250,p 0xd9ab50d5a4baa992628f34518828c2),(500,p 0xd9ab50d5a4baa990628f34518828c2),(167,p 0xd9ab50d5a4baa990628d2c518828c2),(125,p 0x6cc5a89a278e628b1c318818c2),(208,p 0x2d6b2279a318a1c318818c2)] ?_
  decide +kernel

end Pure14L118
