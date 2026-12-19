import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13530 : Forces 14 118 10 [1,6,0,0,0,0,0,4,0,8,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step25953 : Forces 14 118 11 [1,6,9,0,0,0,0,4,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step25954 : Forces 14 118 11 [1,6,9,10,0,0,0,4,0,8,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a8a94941544f18a40a51852882942),(454,p 0x6cd5a8a94941344d14a40a51852882942),(909,p 0x1b316a2a52504d13452902946)] ?_
  decide +kernel

theorem step48026 : Forces 14 118 12 [1,6,9,0,10,0,0,4,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step48027 : Forces 14 118 12 [1,6,9,11,10,0,0,4,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step86277 : Forces 14 118 13 [1,6,9,0,10,11,0,4,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86278 : Forces 14 118 13 [1,6,9,12,10,11,0,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step86279 : Forces 14 118 13 [1,6,9,0,10,11,12,4,0,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step86280 : Forces 14 118 13 [1,6,9,0,10,11,0,4,12,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86281 : Forces 14 118 13 [1,6,9,0,10,11,0,4,0,8,12,2,3] [] Required := by
  refine priced 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0x992940839c2108),(833,p 0x992940739c2108),(1667,p 0x12948739c2108)] ?_
  decide +kernel

theorem step48028 : Forces 14 118 12 [1,6,9,0,10,11,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step86277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86278⟩, True.intro⟩, True.intro⟩, step86279⟩, True.intro⟩, step86280⟩, True.intro⟩, step86281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48029 : Forces 14 118 12 [1,6,9,0,10,0,11,4,0,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step48030 : Forces 14 118 12 [1,6,9,0,10,0,0,4,11,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step48031 : Forces 14 118 12 [1,6,9,0,10,0,0,4,0,8,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25955 : Forces 14 118 11 [1,6,9,0,10,0,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step48026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48027⟩, True.intro⟩, step48028⟩, step48029⟩, True.intro⟩, step48030⟩, True.intro⟩, step48031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48032 : Forces 14 118 12 [1,6,9,0,0,10,0,4,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step48033 : Forces 14 118 12 [1,6,9,11,0,10,0,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x366ad454a4a0a92731118a40c51852882942),(1389,p 0xd9ab51529282641cc3462902946),(277,p 0x992940839c294a)] ?_
  decide +kernel

theorem step86282 : Forces 14 118 13 [1,6,9,0,11,10,0,4,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86283 : Forces 14 118 13 [1,6,9,12,11,10,0,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step86284 : Forces 14 118 13 [1,6,9,0,11,10,12,4,0,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step86285 : Forces 14 118 13 [1,6,9,0,11,10,0,4,12,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86286 : Forces 14 118 13 [1,6,9,0,11,10,0,4,0,8,12,2,3] [] Required := by
  refine priced 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0x992940839c2108),(833,p 0x992940739c2108),(1667,p 0x12948739c2108)] ?_
  decide +kernel

theorem step48034 : Forces 14 118 12 [1,6,9,0,11,10,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step86282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86283⟩, True.intro⟩, True.intro⟩, step86284⟩, True.intro⟩, step86285⟩, True.intro⟩, step86286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48035 : Forces 14 118 12 [1,6,9,0,0,10,11,4,0,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step48036 : Forces 14 118 12 [1,6,9,0,0,10,0,4,11,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step48037 : Forces 14 118 12 [1,6,9,0,0,10,0,4,0,8,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25956 : Forces 14 118 11 [1,6,9,0,0,10,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step48032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48033⟩, step48034⟩, True.intro⟩, step48035⟩, True.intro⟩, step48036⟩, True.intro⟩, step48037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25957 : Forces 14 118 11 [1,6,9,0,0,0,10,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940a49c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step25958 : Forces 14 118 11 [1,6,9,0,0,0,0,4,10,8,0,2,3] [] Required := by
  refine priced 40 [(1,p 0x6cd5a86ad235682aaa678c41862083102),(1,p 0x6cd5a86ad235682aaa678c41852082902),(1,p 0x6cd5a86ad235682a9a268c41852082902),(1,p 0x1b2d6a2689a58841842082102),(1,p 0x226962108)] ?_
  decide +kernel

theorem step25959 : Forces 14 118 11 [1,6,9,0,0,0,0,4,0,8,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13531 : Forces 14 118 10 [1,6,9,0,0,0,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step25953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25954⟩, step25955⟩, step25956⟩, step25957⟩, True.intro⟩, step25958⟩, True.intro⟩, step25959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13532 : Forces 14 118 10 [1,6,0,9,0,0,0,4,0,8,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b35282aaa2414834518828c2),(833,p 0xd9ab51529282689e31482c418820c2)] ?_
  decide +kernel

theorem step25960 : Forces 14 118 11 [1,6,0,0,9,0,0,4,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step48038 : Forces 14 118 12 [1,6,10,0,9,0,0,4,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step48039 : Forces 14 118 12 [1,6,10,11,9,0,0,4,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step86287 : Forces 14 118 13 [1,6,10,0,9,11,0,4,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86288 : Forces 14 118 13 [1,6,10,12,9,11,0,4,0,8,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step86289 : Forces 14 118 13 [1,6,10,0,9,11,12,4,0,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step86290 : Forces 14 118 13 [1,6,10,0,9,11,0,4,12,8,0,2,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step86291 : Forces 14 118 13 [1,6,10,0,9,11,0,4,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48040 : Forces 14 118 12 [1,6,10,0,9,11,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step86287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86288⟩, True.intro⟩, True.intro⟩, step86289⟩, True.intro⟩, step86290⟩, True.intro⟩, step86291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86292 : Forces 14 118 13 [1,6,10,0,9,0,11,4,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step86293 : Forces 14 118 13 [1,6,10,12,9,0,11,4,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step132693 : Forces 14 118 14 [1,6,10,0,9,12,11,4,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132694 : Forces 14 118 14 [1,6,10,13,9,12,11,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step132695 : Forces 14 118 14 [1,6,10,0,9,12,11,4,13,8,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step132696 : Forces 14 118 14 [1,6,10,0,9,12,11,4,0,8,13,2,3] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step86294 : Forces 14 118 13 [1,6,10,0,9,12,11,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step132693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132695⟩, True.intro⟩, step132696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86295 : Forces 14 118 13 [1,6,10,0,9,0,11,4,12,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step86296 : Forces 14 118 13 [1,6,10,0,9,0,11,4,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48041 : Forces 14 118 12 [1,6,10,0,9,0,11,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step86292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86293⟩, True.intro⟩, step86294⟩, True.intro⟩, True.intro⟩, step86295⟩, True.intro⟩, step86296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48042 : Forces 14 118 12 [1,6,10,0,9,0,0,4,11,8,0,2,3] [] Required := by
  refine priced 10005 [(348,p 0x366ad435691ab41554931488c41862083102),(87,p 0x366ad435691ab41554931478c41852082902),(435,p 0x366ad4356918b4154c831468a41852082902),(260,p 0x4463182108)] ?_
  decide +kernel

theorem step48043 : Forces 14 118 12 [1,6,10,0,9,0,0,4,0,8,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25961 : Forces 14 118 11 [1,6,10,0,9,0,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step48038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48039⟩, True.intro⟩, step48040⟩, step48041⟩, True.intro⟩, step48042⟩, True.intro⟩, step48043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25962 : Forces 14 118 11 [1,6,0,10,9,0,0,4,0,8,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d9894154c8314418834518828c2),(1,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step48044 : Forces 14 118 12 [1,6,0,0,9,10,0,4,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step86297 : Forces 14 118 13 [1,6,11,0,9,10,0,4,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86298 : Forces 14 118 13 [1,6,11,12,9,10,0,4,0,8,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step132697 : Forces 14 118 14 [1,6,11,0,9,10,12,4,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132698 : Forces 14 118 14 [1,6,11,13,9,10,12,4,0,8,0,2,3] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step132699 : Forces 14 118 14 [1,6,11,0,9,10,12,4,13,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step132700 : Forces 14 118 14 [1,6,11,0,9,10,12,4,0,8,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step86299 : Forces 14 118 13 [1,6,11,0,9,10,12,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step132697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132699⟩, True.intro⟩, step132700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86300 : Forces 14 118 13 [1,6,11,0,9,10,0,4,12,8,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x1b356a1ab48d5a0a94730939488c41862083102),(185,p 0x1b356a1ab48d5a0a92730839468c41852082902),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step86301 : Forces 14 118 13 [1,6,11,0,9,10,0,4,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48045 : Forces 14 118 12 [1,6,11,0,9,10,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step86297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86298⟩, True.intro⟩, True.intro⟩, step86299⟩, True.intro⟩, step86300⟩, True.intro⟩, step86301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48046 : Forces 14 118 12 [1,6,0,11,9,10,0,4,0,8,0,2,3] [] Required := by
  refine priced 10000 [(182,p 0x366ad46cd4a0a92730939441c834618830c2),(182,p 0x366ad46cd4a0a92730839441c834618830c2),(181,p 0x366ad46cd4a0a92730839441c834518828c2),(546,p 0x1b356a2a52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step86302 : Forces 14 118 13 [1,6,0,0,9,10,11,4,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step86303 : Forces 14 118 13 [1,6,12,0,9,10,11,4,0,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step86304 : Forces 14 118 13 [1,6,0,12,9,10,11,4,0,8,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step86305 : Forces 14 118 13 [1,6,0,0,9,10,11,4,12,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step86306 : Forces 14 118 13 [1,6,0,0,9,10,11,4,0,8,12,2,3] [] Required := by
  refine collision 5 8 9 13 25 ?_
  decide +kernel

theorem step48047 : Forces 14 118 12 [1,6,0,0,9,10,11,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step86302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86303⟩, step86304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86305⟩, True.intro⟩, step86306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48048 : Forces 14 118 12 [1,6,0,0,9,10,0,4,11,8,0,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step48049 : Forces 14 118 12 [1,6,0,0,9,10,0,4,0,8,11,2,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step25963 : Forces 14 118 11 [1,6,0,0,9,10,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step48044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48045⟩, step48046⟩, True.intro⟩, True.intro⟩, step48047⟩, True.intro⟩, step48048⟩, True.intro⟩, step48049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48050 : Forces 14 118 12 [1,6,0,0,9,0,10,4,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step86307 : Forces 14 118 13 [1,6,11,0,9,0,10,4,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step86308 : Forces 14 118 13 [1,6,11,12,9,0,10,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(1111,p 0x366ad454a4a0524e4483143188),(556,p 0x1b356a2a5250292722318a)] ?_
  decide +kernel

theorem step86309 : Forces 14 118 13 [1,6,11,0,9,12,10,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(119,p 0x1b356a366a50292714930949488c41852082902),(1071,p 0x6cd5a8a94940a49c68a41842082102),(358,p 0x1b356a2a52502527162106)] ?_
  decide +kernel

theorem step86310 : Forces 14 118 13 [1,6,11,0,9,0,10,4,12,8,0,2,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a46ad054931488c41852082902),(1,p 0xd9ab50d5a462d04c831468a41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step86311 : Forces 14 118 13 [1,6,11,0,9,0,10,4,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48051 : Forces 14 118 12 [1,6,11,0,9,0,10,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step86307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86308⟩, True.intro⟩, step86309⟩, True.intro⟩, True.intro⟩, step86310⟩, True.intro⟩, step86311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48052 : Forces 14 118 12 [1,6,0,11,9,0,10,4,0,8,0,2,3] [] Required := by
  refine priced 10003 [(500,p 0x366ad46cd4a0524e4c8314418834518828c2),(167,p 0x366ad454a4a0524e44831431882c518828c2),(333,p 0x366ad454a4a04a4e44831431882c418820c2),(167,p 0x366ad454a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step48053 : Forces 14 118 12 [1,6,0,0,9,11,10,4,0,8,0,2,3] [] Required := by
  refine priced 10004 [(152,p 0x366ad46cd4a0524e292612929134518828c2),(909,p 0xd9ab515292814938d2c418820c2),(151,p 0xd9ab515292812938d24418820c2),(303,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step48054 : Forces 14 118 12 [1,6,0,0,9,0,10,4,11,8,0,2,3] [] Required := by
  refine priced 5001 [(58,p 0x366ad435691ab40c59ca92629134518828c2),(291,p 0x1b356a1ab48d5a0a92629134518828c2),(58,p 0x1b356a1ab48d5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step48055 : Forces 14 118 12 [1,6,0,0,9,0,10,4,0,8,11,2,3] [] Required := by
  refine priced 10000 [(294,p 0xd9a940a49c99062912c518828c2),(882,p 0x5494a088c628b24318818c2),(295,p 0x5494a078c628b24318818c2),(882,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step25964 : Forces 14 118 11 [1,6,0,0,9,0,10,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step48050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48051⟩, step48052⟩, True.intro⟩, step48053⟩, True.intro⟩, True.intro⟩, step48054⟩, True.intro⟩, step48055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25965 : Forces 14 118 11 [1,6,0,0,9,0,0,4,10,8,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682aa92628f34518828c2),(454,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step25966 : Forces 14 118 11 [1,6,0,0,9,0,0,4,0,8,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step13533 : Forces 14 118 10 [1,6,0,0,9,0,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step25960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25961⟩, step25962⟩, True.intro⟩, step25963⟩, step25964⟩, True.intro⟩, step25965⟩, True.intro⟩, step25966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25967 : Forces 14 118 11 [1,6,0,0,0,9,0,4,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step48056 : Forces 14 118 12 [1,6,10,0,0,9,0,4,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step48057 : Forces 14 118 12 [1,6,10,11,0,9,0,4,0,8,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94731120a40c51862883142),(833,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step86312 : Forces 14 118 13 [1,6,10,0,11,9,0,4,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86313 : Forces 14 118 13 [1,6,10,12,11,9,0,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8d9a941528e612728839039c6),(209,p 0x366ad46cd4a0a92730839439c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step86314 : Forces 14 118 13 [1,6,10,0,11,9,12,4,0,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step86315 : Forces 14 118 13 [1,6,10,0,11,9,0,4,12,8,0,2,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step86316 : Forces 14 118 13 [1,6,10,0,11,9,0,4,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48058 : Forces 14 118 12 [1,6,10,0,11,9,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step86312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86313⟩, True.intro⟩, True.intro⟩, step86314⟩, True.intro⟩, step86315⟩, True.intro⟩, step86316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48059 : Forces 14 118 12 [1,6,10,0,0,9,11,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e25262268a41842082102),(834,p 0x1b356a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step48060 : Forces 14 118 12 [1,6,10,0,0,9,0,4,11,8,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad435691ab41528e62678c41862083102),(132,p 0x366ad435691ab41528e62268c41852082902),(263,p 0xd98b51320e61a58841842082102),(263,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step48061 : Forces 14 118 12 [1,6,10,0,0,9,0,4,0,8,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25968 : Forces 14 118 11 [1,6,10,0,0,9,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step48056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48057⟩, step48058⟩, True.intro⟩, step48059⟩, True.intro⟩, step48060⟩, True.intro⟩, step48061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25969 : Forces 14 118 11 [1,6,0,10,0,9,0,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step48062 : Forces 14 118 12 [1,6,0,0,10,9,0,4,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step86317 : Forces 14 118 13 [1,6,11,0,10,9,0,4,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86318 : Forces 14 118 13 [1,6,11,12,10,9,0,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8d9a941528e612728839039c6),(209,p 0x366ad46cd4a0a92730839439c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step132701 : Forces 14 118 14 [1,6,11,0,10,9,12,4,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132702 : Forces 14 118 14 [1,6,11,13,10,9,12,4,0,8,0,2,3] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step132703 : Forces 14 118 14 [1,6,11,0,10,9,12,4,13,8,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step132704 : Forces 14 118 14 [1,6,11,0,10,9,12,4,0,8,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step86319 : Forces 14 118 13 [1,6,11,0,10,9,12,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step132701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132703⟩, True.intro⟩, step132704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86320 : Forces 14 118 13 [1,6,11,0,10,9,0,4,12,8,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x1b356a1ab48d5a0a94730939488c41862083102),(185,p 0x1b356a1ab48d5a0a92730839468c41852082902),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step86321 : Forces 14 118 13 [1,6,11,0,10,9,0,4,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48063 : Forces 14 118 12 [1,6,11,0,10,9,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step86317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86318⟩, True.intro⟩, True.intro⟩, step86319⟩, True.intro⟩, step86320⟩, True.intro⟩, step86321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48064 : Forces 14 118 12 [1,6,0,11,10,9,0,4,0,8,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0a92730839441c834618830c2),(278,p 0x366ad46cd4a0a92730839441c834518828c2),(555,p 0x1b356a2a52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step48065 : Forces 14 118 12 [1,6,0,0,10,9,11,4,0,8,0,2,3] [] Required := by
  refine priced 9998 [(112,p 0x366ad46cc4a0524e292612929134518828c2),(562,p 0x1b356a2a5250292712930d2c418820c2),(674,p 0xd9ab515292812938d24418820c2),(225,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step48066 : Forces 14 118 12 [1,6,0,0,10,9,0,4,11,8,0,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step48067 : Forces 14 118 12 [1,6,0,0,10,9,0,4,0,8,11,2,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step25970 : Forces 14 118 11 [1,6,0,0,10,9,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step48062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48063⟩, step48064⟩, True.intro⟩, True.intro⟩, step48065⟩, True.intro⟩, step48066⟩, True.intro⟩, step48067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25971 : Forces 14 118 11 [1,6,0,0,0,9,10,4,0,8,0,2,3] [] Required := by
  refine priced 9999 [(81,p 0x6cd5a8d9a940d49c524c55134618830c2),(569,p 0x6cd5a8a94940a49c4a4c44d2c418820c2),(732,p 0x366ad454a4a04a4e3cd24418820c2),(163,p 0x366ad454a4a04a4e3cb24318818c2)] ?_
  decide +kernel

theorem step25972 : Forces 14 118 11 [1,6,0,0,0,9,0,4,10,8,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step25973 : Forces 14 118 11 [1,6,0,0,0,9,0,4,0,8,10,2,3] [] Required := by
  refine priced 10001 [(667,p 0x1929282641cc3cd24418820c2),(333,p 0x1529282641cc3cd24418820c2),(667,p 0x1529282241cc3cd24318818c2),(333,p 0x1525281e39cc34d24318818c2)] ?_
  decide +kernel

theorem step13534 : Forces 14 118 10 [1,6,0,0,0,9,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step25967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25968⟩, step25969⟩, step25970⟩, True.intro⟩, step25971⟩, True.intro⟩, step25972⟩, True.intro⟩, step25973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25974 : Forces 14 118 11 [1,6,0,0,0,0,9,4,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step25975 : Forces 14 118 11 [1,6,10,0,0,0,9,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940a49c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step25976 : Forces 14 118 11 [1,6,0,10,0,0,9,4,0,8,0,2,3] [] Required := by
  refine priced 9999 [(345,p 0x6cd5a8d98940a49c9a241482c518828c2),(345,p 0x6cd5a8a94940a49c8a231482c418820c2),(344,p 0x6cd5a8a94940a49c89e31482c418820c2),(345,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step48068 : Forces 14 118 12 [1,6,0,0,10,0,9,4,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step48069 : Forces 14 118 12 [1,6,11,0,10,0,9,4,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step48070 : Forces 14 118 12 [1,6,0,11,10,0,9,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0524e4c831439882c518828c2),(833,p 0x366ad454a4a0524e44831431882c418820c2),(278,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step48071 : Forces 14 118 12 [1,6,0,0,10,11,9,4,0,8,0,2,3] [] Required := by
  refine priced 10004 [(152,p 0x366ad46cd4a0524e292612929134518828c2),(909,p 0xd9ab515292814938d2c418820c2),(151,p 0xd9ab515292812938d24418820c2),(303,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step48072 : Forces 14 118 12 [1,6,0,0,10,0,9,4,11,8,0,2,3] [] Required := by
  refine priced 5001 [(58,p 0x366ad435691ab40c59ca92629134518828c2),(291,p 0x1b356a1ab48d5a0a92629134518828c2),(58,p 0x1b356a1ab48d5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step48073 : Forces 14 118 12 [1,6,0,0,10,0,9,4,0,8,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step25977 : Forces 14 118 11 [1,6,0,0,10,0,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step48068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48069⟩, step48070⟩, True.intro⟩, step48071⟩, True.intro⟩, True.intro⟩, step48072⟩, True.intro⟩, step48073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25978 : Forces 14 118 11 [1,6,0,0,0,10,9,4,0,8,0,2,3] [] Required := by
  refine priced 9999 [(81,p 0x6cd5a8d9a940d49c524c55134618830c2),(569,p 0x6cd5a8a94940a49c4a4c44d2c418820c2),(732,p 0x366ad454a4a04a4e3cd24418820c2),(163,p 0x366ad454a4a04a4e3cb24318818c2)] ?_
  decide +kernel

theorem step25979 : Forces 14 118 11 [1,6,0,0,0,0,9,4,10,8,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x366ad42d6916b41344d2c518820c2)] ?_
  decide +kernel

theorem step25980 : Forces 14 118 11 [1,6,0,0,0,0,9,4,0,8,10,2,3] [] Required := by
  refine priced 4998 [(128,p 0x1b352818939144d2c518828c2),(641,p 0x1529281293913cd24418820c2)] ?_
  decide +kernel

theorem step13535 : Forces 14 118 10 [1,6,0,0,0,0,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step25974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25975⟩, step25976⟩, step25977⟩, step25978⟩, True.intro⟩, True.intro⟩, step25979⟩, True.intro⟩, step25980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13536 : Forces 14 118 10 [1,6,0,0,0,0,0,4,9,8,0,2,3] [] Required := by
  refine priced 10005 [(385,p 0xd9ab50d5a462d055544f34518828c2),(192,p 0xd9ab50d5a45ad055344f34518828c2),(385,p 0xd9ab50d5a45ad055344d2c518828c2),(192,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step13537 : Forces 14 118 10 [1,6,0,0,0,0,0,4,0,8,9,2,3] [] Required := by
  refine priced 10001 [(313,p 0x366a5055144d2c418820c2),(1249,p 0x2a52504d13cd24418820c2),(313,p 0x1a59218c6)] ?_
  decide +kernel

theorem step6406 : Forces 14 118 9 [1,6,0,0,0,0,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step13530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13531⟩, step13532⟩, step13533⟩, step13534⟩, step13535⟩, True.intro⟩, step13536⟩, True.intro⟩, step13537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6407 : Forces 14 118 9 [1,6,0,0,0,0,0,4,0,0,8,2,3] [] Required := by
  refine priced 1 [(1,p 0x5494a479a59218c6)] ?_
  decide +kernel

theorem step2812 : Forces 14 118 8 [1,0,6,0,0,0,0,4,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5055344f1883162882),(2,p 0x36daa52504d13cd1083122082),(2,p 0xdaa99294113cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
