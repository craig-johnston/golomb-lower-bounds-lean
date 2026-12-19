import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38039 : Forces 14 118 11 [1,6,0,0,4,0,0,9,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step71952 : Forces 14 118 12 [1,6,10,0,4,0,0,9,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step71953 : Forces 14 118 12 [1,6,10,11,4,0,0,9,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step118914 : Forces 14 118 13 [1,6,10,0,4,11,0,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step118915 : Forces 14 118 13 [1,6,10,12,4,11,0,9,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step153301 : Forces 14 118 14 [1,6,10,0,4,11,12,9,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153302 : Forces 14 118 14 [1,6,10,13,4,11,12,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step153303 : Forces 14 118 14 [1,6,10,0,4,11,12,9,13,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step153304 : Forces 14 118 14 [1,6,10,0,4,11,12,9,0,8,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118916 : Forces 14 118 13 [1,6,10,0,4,11,12,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step153301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153303⟩, True.intro⟩, step153304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153305 : Forces 14 118 14 [1,6,10,0,4,11,0,9,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153306 : Forces 14 118 14 [1,6,10,13,4,11,0,9,12,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step170009 : Forces 14 118 15 [1,6,10,0,4,11,13,9,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step170010 : Forces 14 118 15 [1,6,10,14,4,11,13,9,12,8,0,3,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step170011 : Forces 14 118 15 [1,6,10,0,4,11,13,9,12,8,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step153307 : Forces 14 118 14 [1,6,10,0,4,11,13,9,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step170009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153308 : Forces 14 118 14 [1,6,10,0,4,11,0,9,12,8,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118917 : Forces 14 118 13 [1,6,10,0,4,11,0,9,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step153305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153306⟩, True.intro⟩, True.intro⟩, step153307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118918 : Forces 14 118 13 [1,6,10,0,4,11,0,9,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71954 : Forces 14 118 12 [1,6,10,0,4,11,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118915⟩, True.intro⟩, True.intro⟩, step118916⟩, True.intro⟩, step118917⟩, True.intro⟩, step118918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118919 : Forces 14 118 13 [1,6,10,0,4,0,11,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118920 : Forces 14 118 13 [1,6,10,12,4,0,11,9,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step118921 : Forces 14 118 13 [1,6,10,0,4,12,11,9,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step118922 : Forces 14 118 13 [1,6,10,0,4,0,11,9,12,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step118923 : Forces 14 118 13 [1,6,10,0,4,0,11,9,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71955 : Forces 14 118 12 [1,6,10,0,4,0,11,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118920⟩, True.intro⟩, step118921⟩, True.intro⟩, True.intro⟩, step118922⟩, True.intro⟩, step118923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118924 : Forces 14 118 13 [1,6,10,0,4,0,0,9,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step118925 : Forces 14 118 13 [1,6,10,12,4,0,0,9,11,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step118926 : Forces 14 118 13 [1,6,10,0,4,12,0,9,11,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step153309 : Forces 14 118 14 [1,6,10,0,4,0,12,9,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153310 : Forces 14 118 14 [1,6,10,13,4,0,12,9,11,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step153311 : Forces 14 118 14 [1,6,10,0,4,13,12,9,11,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step153312 : Forces 14 118 14 [1,6,10,0,4,0,12,9,11,8,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118927 : Forces 14 118 13 [1,6,10,0,4,0,12,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step153309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153310⟩, True.intro⟩, step153311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118928 : Forces 14 118 13 [1,6,10,0,4,0,0,9,11,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71956 : Forces 14 118 12 [1,6,10,0,4,0,0,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step118924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118925⟩, True.intro⟩, step118926⟩, step118927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71957 : Forces 14 118 12 [1,6,10,0,4,0,0,9,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38040 : Forces 14 118 11 [1,6,10,0,4,0,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step71952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71953⟩, True.intro⟩, step71954⟩, step71955⟩, True.intro⟩, step71956⟩, True.intro⟩, step71957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38041 : Forces 14 118 11 [1,6,0,10,4,0,0,9,0,8,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d9694154c8314418834518828c2),(527,p 0x6cd5a8d94941344831439882c518828c2)] ?_
  decide +kernel

theorem step71958 : Forces 14 118 12 [1,6,0,0,4,10,0,9,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step118929 : Forces 14 118 13 [1,6,11,0,4,10,0,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step118930 : Forces 14 118 13 [1,6,11,12,4,10,0,9,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step153313 : Forces 14 118 14 [1,6,11,0,4,10,12,9,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153314 : Forces 14 118 14 [1,6,11,13,4,10,12,9,0,8,0,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step153315 : Forces 14 118 14 [1,6,11,0,4,10,12,9,13,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step153316 : Forces 14 118 14 [1,6,11,0,4,10,12,9,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118931 : Forces 14 118 13 [1,6,11,0,4,10,12,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step153313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153315⟩, True.intro⟩, step153316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153317 : Forces 14 118 14 [1,6,11,0,4,10,0,9,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153318 : Forces 14 118 14 [1,6,11,13,4,10,0,9,12,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step178779 : Forces 14 118 16 [1,6,11,0,4,10,13,9,12,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178780 : Forces 14 118 16 [1,6,11,15,4,10,13,9,12,8,0,3,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step178781 : Forces 14 118 16 [1,6,11,0,4,10,13,9,12,8,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170012 : Forces 14 118 15 [1,6,11,0,4,10,13,9,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step178779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153319 : Forces 14 118 14 [1,6,11,0,4,10,13,9,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170012
  decide +kernel

theorem step153320 : Forces 14 118 14 [1,6,11,0,4,10,0,9,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118932 : Forces 14 118 13 [1,6,11,0,4,10,0,9,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step153317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153318⟩, True.intro⟩, True.intro⟩, step153319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118933 : Forces 14 118 13 [1,6,11,0,4,10,0,9,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step71959 : Forces 14 118 12 [1,6,11,0,4,10,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118930⟩, True.intro⟩, True.intro⟩, step118931⟩, True.intro⟩, step118932⟩, True.intro⟩, step118933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71960 : Forces 14 118 12 [1,6,0,11,4,10,0,9,0,8,0,3,2] [] Required := by
  refine priced 10004 [(541,p 0x366ad46cd4a0a92730939441c834618830c2),(270,p 0x366ad45ca4a0990730839439c82c518828c2),(270,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step118934 : Forces 14 118 13 [1,6,0,0,4,10,11,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step153321 : Forces 14 118 14 [1,6,12,0,4,10,11,9,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153322 : Forces 14 118 14 [1,6,12,13,4,10,11,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step153323 : Forces 14 118 14 [1,6,12,0,4,10,11,9,13,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step153324 : Forces 14 118 14 [1,6,12,0,4,10,11,9,0,8,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step118935 : Forces 14 118 13 [1,6,12,0,4,10,11,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step153321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153323⟩, True.intro⟩, step153324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118936 : Forces 14 118 13 [1,6,0,12,4,10,11,9,0,8,0,3,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e2c418820c2),(1,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step118937 : Forces 14 118 13 [1,6,0,0,4,10,11,9,12,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step118938 : Forces 14 118 13 [1,6,0,0,4,10,11,9,0,8,12,3,2] [] Required := by
  refine collision 4 7 9 13 25 ?_
  decide +kernel

theorem step71961 : Forces 14 118 12 [1,6,0,0,4,10,11,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118935⟩, step118936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118937⟩, True.intro⟩, step118938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71962 : Forces 14 118 12 [1,6,0,0,4,10,0,9,11,8,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0x366ad435691ab41528e612728f34618830c2),(416,p 0x366ad435691ab41528e612728f34518828c2)] ?_
  decide +kernel

theorem step71963 : Forces 14 118 12 [1,6,0,0,4,10,0,9,0,8,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38042 : Forces 14 118 11 [1,6,0,0,4,10,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step71958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71959⟩, step71960⟩, True.intro⟩, True.intro⟩, step71961⟩, True.intro⟩, step71962⟩, True.intro⟩, step71963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71964 : Forces 14 118 12 [1,6,0,0,4,0,10,9,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step118939 : Forces 14 118 13 [1,6,11,0,4,0,10,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118940 : Forces 14 118 13 [1,6,11,12,4,0,10,9,0,8,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step153325 : Forces 14 118 14 [1,6,11,0,4,12,10,9,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153326 : Forces 14 118 14 [1,6,11,13,4,12,10,9,0,8,0,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step153327 : Forces 14 118 14 [1,6,11,0,4,12,10,9,13,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step153328 : Forces 14 118 14 [1,6,11,0,4,12,10,9,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118941 : Forces 14 118 13 [1,6,11,0,4,12,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step153325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153327⟩, True.intro⟩, step153328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153329 : Forces 14 118 14 [1,6,11,0,4,0,10,9,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153330 : Forces 14 118 14 [1,6,11,13,4,0,10,9,12,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step153331 : Forces 14 118 14 [1,6,11,0,4,13,10,9,12,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step153332 : Forces 14 118 14 [1,6,11,0,4,0,10,9,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118942 : Forces 14 118 13 [1,6,11,0,4,0,10,9,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step153329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153330⟩, True.intro⟩, step153331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118943 : Forces 14 118 13 [1,6,11,0,4,0,10,9,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step71965 : Forces 14 118 12 [1,6,11,0,4,0,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118940⟩, True.intro⟩, step118941⟩, True.intro⟩, True.intro⟩, step118942⟩, True.intro⟩, step118943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71966 : Forces 14 118 12 [1,6,0,11,4,0,10,9,0,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step118944 : Forces 14 118 13 [1,6,0,0,4,11,10,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step118945 : Forces 14 118 13 [1,6,12,0,4,11,10,9,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step118946 : Forces 14 118 13 [1,6,0,12,4,11,10,9,0,8,0,3,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e2c418820c2),(1,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step118947 : Forces 14 118 13 [1,6,0,0,4,11,10,9,12,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step118948 : Forces 14 118 13 [1,6,0,0,4,11,10,9,0,8,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step71967 : Forces 14 118 12 [1,6,0,0,4,11,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118945⟩, step118946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118947⟩, True.intro⟩, step118948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71968 : Forces 14 118 12 [1,6,0,0,4,0,10,9,11,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step71969 : Forces 14 118 12 [1,6,0,0,4,0,10,9,0,8,11,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step38043 : Forces 14 118 11 [1,6,0,0,4,0,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step71964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71965⟩, step71966⟩, True.intro⟩, step71967⟩, True.intro⟩, True.intro⟩, step71968⟩, True.intro⟩, step71969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71970 : Forces 14 118 12 [1,6,0,0,4,0,0,9,10,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step71971 : Forces 14 118 12 [1,6,11,0,4,0,0,9,10,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step71972 : Forces 14 118 12 [1,6,0,11,4,0,0,9,10,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step71973 : Forces 14 118 12 [1,6,0,0,4,11,0,9,10,8,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step71974 : Forces 14 118 12 [1,6,0,0,4,0,11,9,10,8,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step71975 : Forces 14 118 12 [1,6,0,0,4,0,0,9,10,8,11,3,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step38044 : Forces 14 118 11 [1,6,0,0,4,0,0,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step71970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71971⟩, step71972⟩, True.intro⟩, step71973⟩, step71974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38045 : Forces 14 118 11 [1,6,0,0,4,0,0,9,0,8,10,3,2] [] Required := by
  refine priced 80 [(2,p 0x1b31282a990629134518828c2),(4,p 0x1b292826890628f2c518828c2),(5,p 0x1525282278e628b1c318818c2),(3,p 0x1525282268c628b1c318818c2)] ?_
  decide +kernel

theorem step20432 : Forces 14 118 10 [1,6,0,0,4,0,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step38039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38040⟩, step38041⟩, True.intro⟩, step38042⟩, step38043⟩, True.intro⟩, step38044⟩, True.intro⟩, step38045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38046 : Forces 14 118 11 [1,6,0,0,4,0,0,0,9,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa990628f34518828c2),(2,p 0x6cd5a8aa688e628d24418820c2),(2,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step38047 : Forces 14 118 11 [1,6,10,0,4,0,0,0,9,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step38048 : Forces 14 118 11 [1,6,0,10,4,0,0,0,9,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step71976 : Forces 14 118 12 [1,6,0,0,4,10,0,0,9,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step71977 : Forces 14 118 12 [1,6,11,0,4,10,0,0,9,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step71978 : Forces 14 118 12 [1,6,0,11,4,10,0,0,9,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step118949 : Forces 14 118 13 [1,6,0,0,4,10,11,0,9,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step153333 : Forces 14 118 14 [1,6,12,0,4,10,11,0,9,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153334 : Forces 14 118 14 [1,6,12,13,4,10,11,0,9,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step178782 : Forces 14 118 16 [1,6,12,0,4,10,11,13,9,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178783 : Forces 14 118 16 [1,6,12,15,4,10,11,13,9,8,0,3,2] [] Required := by
  refine collision 2 6 6 10 41 ?_
  decide +kernel

theorem step178784 : Forces 14 118 16 [1,6,12,0,4,10,11,13,9,8,15,3,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step170013 : Forces 14 118 15 [1,6,12,0,4,10,11,13,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step178782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153335 : Forces 14 118 14 [1,6,12,0,4,10,11,13,9,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170013
  decide +kernel

theorem step153336 : Forces 14 118 14 [1,6,12,0,4,10,11,0,9,8,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step118950 : Forces 14 118 13 [1,6,12,0,4,10,11,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step153333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153335⟩, True.intro⟩, True.intro⟩, step153336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118951 : Forces 14 118 13 [1,6,0,12,4,10,11,0,9,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step118952 : Forces 14 118 13 [1,6,0,0,4,10,11,12,9,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step118953 : Forces 14 118 13 [1,6,0,0,4,10,11,0,9,8,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step71979 : Forces 14 118 12 [1,6,0,0,4,10,11,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step118949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118950⟩, step118951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118952⟩, True.intro⟩, True.intro⟩, step118953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71980 : Forces 14 118 12 [1,6,0,0,4,10,0,11,9,8,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step71981 : Forces 14 118 12 [1,6,0,0,4,10,0,0,9,8,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38049 : Forces 14 118 11 [1,6,0,0,4,10,0,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step71976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71977⟩, step71978⟩, True.intro⟩, True.intro⟩, step71979⟩, step71980⟩, True.intro⟩, True.intro⟩, step71981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71982 : Forces 14 118 12 [1,6,0,0,4,0,10,0,9,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step71983 : Forces 14 118 12 [1,6,11,0,4,0,10,0,9,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step71984 : Forces 14 118 12 [1,6,0,11,4,0,10,0,9,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step118954 : Forces 14 118 13 [1,6,0,0,4,11,10,0,9,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step153337 : Forces 14 118 14 [1,6,12,0,4,11,10,0,9,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153338 : Forces 14 118 14 [1,6,12,13,4,11,10,0,9,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step170014 : Forces 14 118 15 [1,6,12,0,4,11,10,13,9,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step170015 : Forces 14 118 15 [1,6,12,14,4,11,10,13,9,8,0,3,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step170016 : Forces 14 118 15 [1,6,12,0,4,11,10,13,9,8,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step153339 : Forces 14 118 14 [1,6,12,0,4,11,10,13,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step170014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153340 : Forces 14 118 14 [1,6,12,0,4,11,10,0,9,8,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step118955 : Forces 14 118 13 [1,6,12,0,4,11,10,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step153337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153339⟩, True.intro⟩, True.intro⟩, step153340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118956 : Forces 14 118 13 [1,6,0,12,4,11,10,0,9,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step118957 : Forces 14 118 13 [1,6,0,0,4,11,10,12,9,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step118958 : Forces 14 118 13 [1,6,0,0,4,11,10,0,9,8,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step71985 : Forces 14 118 12 [1,6,0,0,4,11,10,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step118954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118955⟩, step118956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118957⟩, True.intro⟩, True.intro⟩, step118958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71986 : Forces 14 118 12 [1,6,0,0,4,0,10,11,9,8,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step71987 : Forces 14 118 12 [1,6,0,0,4,0,10,0,9,8,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step38050 : Forces 14 118 11 [1,6,0,0,4,0,10,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step71982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71983⟩, step71984⟩, True.intro⟩, step71985⟩, True.intro⟩, step71986⟩, True.intro⟩, True.intro⟩, step71987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38051 : Forces 14 118 11 [1,6,0,0,4,0,0,10,9,8,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682a992628f34518828c2),(454,p 0x6cd5a86ad22d682a992628f34518828c2)] ?_
  decide +kernel

theorem step38052 : Forces 14 118 11 [1,6,0,0,4,0,0,0,9,8,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step20433 : Forces 14 118 10 [1,6,0,0,4,0,0,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step38046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38047⟩, step38048⟩, True.intro⟩, step38049⟩, step38050⟩, step38051⟩, True.intro⟩, True.intro⟩, step38052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20434 : Forces 14 118 10 [1,6,0,0,4,0,0,0,0,8,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x2a9a278c628b1c318818c2)] ?_
  decide +kernel

end Pure14L118
