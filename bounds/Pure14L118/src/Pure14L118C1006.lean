import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42359 : Forces 14 118 11 [3,1,0,0,9,6,0,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step42360 : Forces 14 118 11 [3,1,10,0,9,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x6cd5a8daea92730839478c41862083102),(454,p 0x6cd5a8baa990730839468a41852082902),(2273,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step42361 : Forces 14 118 11 [3,1,0,10,9,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x6cd5a8daea92730839439c834518828c2),(278,p 0x366ad455344839839ca24418820c2)] ?_
  decide +kernel

theorem step80932 : Forces 14 118 12 [3,1,0,0,9,6,10,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step80933 : Forces 14 118 12 [3,1,11,0,9,6,10,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80934 : Forces 14 118 12 [3,1,0,11,9,6,10,0,0,8,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x366ad46d72907148309414420834618830c2),(1,p 0x1b356a36a928389418420a34618830c2),(1,p 0x1b356a36a928389418420a2c518820c2),(2,p 0xd9ab5154c841c420c1c318818c2)] ?_
  decide +kernel

theorem step129042 : Forces 14 118 13 [3,1,0,0,9,6,10,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129043 : Forces 14 118 13 [3,1,12,0,9,6,10,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step129044 : Forces 14 118 13 [3,1,0,12,9,6,10,11,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step158697 : Forces 14 118 14 [3,1,0,0,9,6,10,11,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step158698 : Forces 14 118 14 [3,1,13,0,9,6,10,11,12,8,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48b5a078c41862083102),(2308,p 0x5ad6)] ?_
  decide +kernel

theorem step158699 : Forces 14 118 14 [3,1,0,13,9,6,10,11,12,8,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad02c518828c2),(370,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step158700 : Forces 14 118 14 [3,1,0,0,9,6,10,11,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step129045 : Forces 14 118 13 [3,1,0,0,9,6,10,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step158697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158698⟩, step158699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129046 : Forces 14 118 13 [3,1,0,0,9,6,10,11,0,8,12,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step80935 : Forces 14 118 12 [3,1,0,0,9,6,10,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129043⟩, step129044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129045⟩, True.intro⟩, step129046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129047 : Forces 14 118 13 [3,1,0,0,9,6,10,0,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step129048 : Forces 14 118 13 [3,1,12,0,9,6,10,0,11,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step129049 : Forces 14 118 13 [3,1,0,12,9,6,10,0,11,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step129050 : Forces 14 118 13 [3,1,0,0,9,6,10,12,11,8,0,5,2] [] Required := by
  refine priced 10003 [(755,p 0x366ad435691ab40f34618830c2),(188,p 0xd96b5091c318818c2),(189,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step129051 : Forces 14 118 13 [3,1,0,0,9,6,10,0,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step80936 : Forces 14 118 12 [3,1,0,0,9,6,10,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step129047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129048⟩, step129049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129050⟩, True.intro⟩, True.intro⟩, step129051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80937 : Forces 14 118 12 [3,1,0,0,9,6,10,0,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step42362 : Forces 14 118 11 [3,1,0,0,9,6,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step80932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80933⟩, step80934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80935⟩, step80936⟩, True.intro⟩, step80937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80938 : Forces 14 118 12 [3,1,0,0,9,6,0,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step80939 : Forces 14 118 12 [3,1,11,0,9,6,0,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80940 : Forces 14 118 12 [3,1,0,11,9,6,0,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0x366ad46cd4a0a94730939441c834618830c2),(209,p 0x366ad46cd4a0a92730839441c834618830c2),(833,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step129052 : Forces 14 118 13 [3,1,0,0,9,6,11,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129053 : Forces 14 118 13 [3,1,12,0,9,6,11,10,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step129054 : Forces 14 118 13 [3,1,0,12,9,6,11,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step129055 : Forces 14 118 13 [3,1,0,0,9,6,11,10,12,8,0,5,2] [] Required := by
  refine priced 10003 [(755,p 0x366ad435691ab40f34618830c2),(188,p 0xd96b5091c318818c2),(189,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step129056 : Forces 14 118 13 [3,1,0,0,9,6,11,10,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step80941 : Forces 14 118 12 [3,1,0,0,9,6,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129053⟩, step129054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129055⟩, True.intro⟩, step129056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80942 : Forces 14 118 12 [3,1,0,0,9,6,0,10,11,8,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step80943 : Forces 14 118 12 [3,1,0,0,9,6,0,10,0,8,11,5,2] [] Required := by
  refine priced 9999 [(172,p 0xd9a941524e612729134618830c2),(345,p 0xd96941324e610728f34618828c2),(690,p 0xa9294111ce60e728d1c318818c2),(690,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step42363 : Forces 14 118 11 [3,1,0,0,9,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step80938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80939⟩, step80940⟩, True.intro⟩, True.intro⟩, step80941⟩, True.intro⟩, step80942⟩, True.intro⟩, step80943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80944 : Forces 14 118 12 [3,1,0,0,9,6,0,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step80945 : Forces 14 118 12 [3,1,11,0,9,6,0,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80946 : Forces 14 118 12 [3,1,0,11,9,6,0,0,10,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step129057 : Forces 14 118 13 [3,1,0,0,9,6,11,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step129058 : Forces 14 118 13 [3,1,12,0,9,6,11,0,10,8,0,5,2] [] Required := by
  refine priced 10002 [(811,p 0x1b356a1ab497290712830941478c41862082902),(270,p 0xd96b5084202108),(811,p 0xb5ac4210)] ?_
  decide +kernel

theorem step129059 : Forces 14 118 13 [3,1,0,12,9,6,11,0,10,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step129060 : Forces 14 118 13 [3,1,0,0,9,6,11,12,10,8,0,5,2] [] Required := by
  refine priced 10003 [(755,p 0x366ad435691ab40f34618830c2),(188,p 0xd96b5091c318818c2),(189,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step129061 : Forces 14 118 13 [3,1,0,0,9,6,11,0,10,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step80947 : Forces 14 118 12 [3,1,0,0,9,6,11,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step129057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129058⟩, step129059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129060⟩, True.intro⟩, True.intro⟩, step129061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80948 : Forces 14 118 12 [3,1,0,0,9,6,0,11,10,8,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step80949 : Forces 14 118 12 [3,1,0,0,9,6,0,0,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step42364 : Forces 14 118 11 [3,1,0,0,9,6,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step80944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80945⟩, step80946⟩, True.intro⟩, True.intro⟩, step80947⟩, step80948⟩, True.intro⟩, True.intro⟩, step80949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42365 : Forces 14 118 11 [3,1,0,0,9,6,0,0,0,8,10,5,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step22482 : Forces 14 118 10 [3,1,0,0,9,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step42359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42360⟩, step42361⟩, True.intro⟩, True.intro⟩, step42362⟩, step42363⟩, step42364⟩, True.intro⟩, step42365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42366 : Forces 14 118 11 [3,1,0,0,0,6,9,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step42367 : Forces 14 118 11 [3,1,10,0,0,6,9,0,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8aaa420e21061e58841842082102),(1428,p 0x16b59521081a2108),(1429,p 0x132108162108)] ?_
  decide +kernel

theorem step42368 : Forces 14 118 11 [3,1,0,10,0,6,9,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8daa520e250622394834618828c2),(445,p 0x6cd5a8daa520e25062239482c518820c2),(666,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80950 : Forces 14 118 12 [3,1,0,0,10,6,9,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step80951 : Forces 14 118 12 [3,1,11,0,10,6,9,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step80952 : Forces 14 118 12 [3,1,0,11,10,6,9,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(637,p 0x366ad46d72907148308414420834618828c2),(64,p 0x1b356a36a948389418420a2c518820c2),(382,p 0xd9ab5174c841c420c24418820c2),(63,p 0xd9ab5154c841c420c1c318818c2)] ?_
  decide +kernel

theorem step129062 : Forces 14 118 13 [3,1,0,0,10,6,9,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129063 : Forces 14 118 13 [3,1,12,0,10,6,9,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step129064 : Forces 14 118 13 [3,1,0,12,10,6,9,11,0,8,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0xd9ab51b2d2814938a4984a4a34618830c2),(667,p 0x366ad45ca4a04a4e24418820c2),(333,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129065 : Forces 14 118 13 [3,1,0,0,10,6,9,11,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step129066 : Forces 14 118 13 [3,1,0,0,10,6,9,11,0,8,12,5,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step80953 : Forces 14 118 12 [3,1,0,0,10,6,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129063⟩, step129064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129065⟩, True.intro⟩, step129066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129067 : Forces 14 118 13 [3,1,0,0,10,6,9,0,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step129068 : Forces 14 118 13 [3,1,12,0,10,6,9,0,11,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step129069 : Forces 14 118 13 [3,1,0,12,10,6,9,0,11,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step129070 : Forces 14 118 13 [3,1,0,0,10,6,9,12,11,8,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad4356916b40f34618828c2),(416,p 0x366ad4356916b40f34518828c2),(417,p 0xd96b5091c318818c2)] ?_
  decide +kernel

theorem step129071 : Forces 14 118 13 [3,1,0,0,10,6,9,0,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step80954 : Forces 14 118 12 [3,1,0,0,10,6,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step129067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129068⟩, step129069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129070⟩, True.intro⟩, True.intro⟩, step129071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80955 : Forces 14 118 12 [3,1,0,0,10,6,9,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step42369 : Forces 14 118 11 [3,1,0,0,10,6,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step80950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80951⟩, step80952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80953⟩, step80954⟩, True.intro⟩, step80955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80956 : Forces 14 118 12 [3,1,0,0,0,6,9,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step80957 : Forces 14 118 12 [3,1,11,0,0,6,9,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step80958 : Forces 14 118 12 [3,1,0,11,0,6,9,10,0,8,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cb4a0524e292626414834618830c2),(139,p 0x366ad46cb4a0524e252622394824418820c2),(972,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step129072 : Forces 14 118 13 [3,1,0,0,11,6,9,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129073 : Forces 14 118 13 [3,1,12,0,11,6,9,10,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step129074 : Forces 14 118 13 [3,1,0,12,11,6,9,10,0,8,0,5,2] [] Required := by
  refine priced 4998 [(156,p 0xd9ab51b352816938a498524a3c718830c2),(469,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129075 : Forces 14 118 13 [3,1,0,0,11,6,9,10,12,8,0,5,2] [] Required := by
  refine priced 9999 [(408,p 0x366ad4356916b40f34618828c2),(816,p 0x1b356a16b48d24418820c2),(205,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step129076 : Forces 14 118 13 [3,1,0,0,11,6,9,10,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80959 : Forces 14 118 12 [3,1,0,0,11,6,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129073⟩, step129074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129075⟩, True.intro⟩, step129076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80960 : Forces 14 118 12 [3,1,0,0,0,6,9,10,11,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step80961 : Forces 14 118 12 [3,1,0,0,0,6,9,10,0,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step42370 : Forces 14 118 11 [3,1,0,0,0,6,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step80956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80957⟩, step80958⟩, step80959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80960⟩, True.intro⟩, step80961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80962 : Forces 14 118 12 [3,1,0,0,0,6,9,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step80963 : Forces 14 118 12 [3,1,11,0,0,6,9,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step80964 : Forces 14 118 12 [3,1,0,11,0,6,9,0,10,8,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x366ad435692a520e290622394834618828c2),(312,p 0x366ad435692a520e25062239482c518828c2),(312,p 0x366ad42d692a4a0e25061e314824418820c2),(313,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step129077 : Forces 14 118 13 [3,1,0,0,11,6,9,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step129078 : Forces 14 118 13 [3,1,12,0,11,6,9,0,10,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step129079 : Forces 14 118 13 [3,1,0,12,11,6,9,0,10,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step129080 : Forces 14 118 13 [3,1,0,0,11,6,9,12,10,8,0,5,2] [] Required := by
  refine priced 9999 [(408,p 0x366ad4356916b40f34618828c2),(816,p 0x1b356a16b48d24418820c2),(205,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step129081 : Forces 14 118 13 [3,1,0,0,11,6,9,0,10,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step80965 : Forces 14 118 12 [3,1,0,0,11,6,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step129077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129078⟩, step129079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129080⟩, True.intro⟩, True.intro⟩, step129081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80966 : Forces 14 118 12 [3,1,0,0,0,6,9,11,10,8,0,5,2] [] Required := by
  refine priced 10000 [(465,p 0xd9ab50d5a45ad04cf34618828c2),(698,p 0x6cd5a85ad23cd24418820c2),(116,p 0x6ad63491c318818c2),(116,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step80967 : Forces 14 118 12 [3,1,0,0,0,6,9,0,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step42371 : Forces 14 118 11 [3,1,0,0,0,6,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step80962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80963⟩, step80964⟩, step80965⟩, True.intro⟩, True.intro⟩, step80966⟩, True.intro⟩, True.intro⟩, step80967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42372 : Forces 14 118 11 [3,1,0,0,0,6,9,0,0,8,10,5,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step22483 : Forces 14 118 10 [3,1,0,0,0,6,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step42366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42367⟩, step42368⟩, step42369⟩, True.intro⟩, True.intro⟩, step42370⟩, step42371⟩, True.intro⟩, step42372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42373 : Forces 14 118 11 [3,1,0,0,0,6,0,9,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step129082 : Forces 14 118 13 [3,1,10,0,0,6,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step129083 : Forces 14 118 13 [3,1,10,12,0,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 5 [(1,p 0x6cc5a8a94941120e61a3148),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step158701 : Forces 14 118 14 [3,1,10,0,12,6,0,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158702 : Forces 14 118 14 [3,1,10,13,12,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step158703 : Forces 14 118 14 [3,1,10,0,12,6,13,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c68841842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step180313 : Forces 14 118 16 [3,1,10,0,12,6,0,9,13,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step180314 : Forces 14 118 16 [3,1,10,15,12,6,0,9,13,8,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0a94730839439c8)] ?_
  decide +kernel

theorem step180315 : Forces 14 118 16 [3,1,10,0,12,6,15,9,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step180316 : Forces 14 118 16 [3,1,10,0,12,6,0,9,13,8,15,5,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step172667 : Forces 14 118 15 [3,1,10,0,12,6,0,9,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step180313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180314⟩, True.intro⟩, True.intro⟩, step180315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158704 : Forces 14 118 14 [3,1,10,0,12,6,0,9,13,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step172667
  decide +kernel

theorem step158705 : Forces 14 118 14 [3,1,10,0,12,6,0,9,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step129084 : Forces 14 118 13 [3,1,10,0,12,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step158701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158702⟩, True.intro⟩, True.intro⟩, step158703⟩, True.intro⟩, step158704⟩, True.intro⟩, step158705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129085 : Forces 14 118 13 [3,1,10,0,0,6,12,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e68841842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step158706 : Forces 14 118 14 [3,1,10,0,0,6,0,9,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step158707 : Forces 14 118 14 [3,1,10,13,0,6,0,9,12,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab5111ce61a2948),(5000,p 0x739c294a)] ?_
  decide +kernel

theorem step180317 : Forces 14 118 16 [3,1,10,0,13,6,0,9,12,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step180318 : Forces 14 118 16 [3,1,10,15,13,6,0,9,12,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step180319 : Forces 14 118 16 [3,1,10,0,13,6,15,9,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step180320 : Forces 14 118 16 [3,1,10,0,13,6,0,9,12,8,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step172668 : Forces 14 118 15 [3,1,10,0,13,6,0,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step180317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180318⟩, True.intro⟩, True.intro⟩, step180319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158708 : Forces 14 118 14 [3,1,10,0,13,6,0,9,12,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step172668
  decide +kernel

theorem step158709 : Forces 14 118 14 [3,1,10,0,0,6,13,9,12,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a1e68841842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step158710 : Forces 14 118 14 [3,1,10,0,0,6,0,9,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step129086 : Forces 14 118 13 [3,1,10,0,0,6,0,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step158706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158707⟩, step158708⟩, True.intro⟩, step158709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129087 : Forces 14 118 13 [3,1,10,0,0,6,0,9,0,8,12,5,2] [] Required := by
  refine priced 11 [(2,p 0xa94941120e61a58841842082102),(1,p 0x99294111ce61a2108),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step80968 : Forces 14 118 12 [3,1,10,0,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129083⟩, step129084⟩, True.intro⟩, step129085⟩, True.intro⟩, step129086⟩, True.intro⟩, step129087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42374 : Forces 14 118 11 [3,1,10,0,0,6,0,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step80968
  decide +kernel

theorem step42375 : Forces 14 118 11 [3,1,0,10,0,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 9996 [(180,p 0x6cd5a8d9a941728e626414834618830c2),(90,p 0x6cd5a8d9a941524e622414834618830c2),(45,p 0x6cd5a8d9a941524e622394834618830c2),(90,p 0x6cd5a8d96941524e622394834618830c2),(856,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step80969 : Forces 14 118 12 [3,1,0,0,10,6,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step158711 : Forces 14 118 14 [3,1,11,0,10,6,0,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158712 : Forces 14 118 14 [3,1,11,13,10,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step172669 : Forces 14 118 15 [3,1,11,0,10,6,13,9,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172670 : Forces 14 118 15 [3,1,11,14,10,6,13,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step172671 : Forces 14 118 15 [3,1,11,0,10,6,13,9,14,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step172672 : Forces 14 118 15 [3,1,11,0,10,6,13,9,0,8,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step158713 : Forces 14 118 14 [3,1,11,0,10,6,13,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step172669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172671⟩, True.intro⟩, step172672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172673 : Forces 14 118 15 [3,1,11,0,10,6,0,9,13,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step172674 : Forces 14 118 15 [3,1,11,14,10,6,0,9,13,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step172675 : Forces 14 118 15 [3,1,11,0,10,6,14,9,13,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step172676 : Forces 14 118 15 [3,1,11,0,10,6,0,9,13,8,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step158714 : Forces 14 118 14 [3,1,11,0,10,6,0,9,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step172673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172674⟩, True.intro⟩, True.intro⟩, step172675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158715 : Forces 14 118 14 [3,1,11,0,10,6,0,9,0,8,13,5,2] [] Required := by
  refine priced 5000 [(769,p 0x54a4a0890730739468841842082102),(385,p 0x2a4a504473982108),(769,p 0x4a52)] ?_
  decide +kernel

theorem step129088 : Forces 14 118 13 [3,1,11,0,10,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step158711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158712⟩, True.intro⟩, True.intro⟩, step158713⟩, True.intro⟩, step158714⟩, True.intro⟩, step158715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80970 : Forces 14 118 12 [3,1,11,0,10,6,0,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step129088
  decide +kernel

theorem step80971 : Forces 14 118 12 [3,1,0,11,10,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0x366ad46cd4a0a94730939441c834618830c2),(209,p 0x366ad46cd4a0a92730839441c834618830c2),(833,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step129089 : Forces 14 118 13 [3,1,0,0,10,6,11,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129090 : Forces 14 118 13 [3,1,12,0,10,6,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step129091 : Forces 14 118 13 [3,1,0,12,10,6,11,9,0,8,0,5,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step129092 : Forces 14 118 13 [3,1,0,0,10,6,11,9,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step129093 : Forces 14 118 13 [3,1,0,0,10,6,11,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step80972 : Forces 14 118 12 [3,1,0,0,10,6,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129090⟩, step129091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129092⟩, True.intro⟩, step129093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80973 : Forces 14 118 12 [3,1,0,0,10,6,0,9,11,8,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step80974 : Forces 14 118 12 [3,1,0,0,10,6,0,9,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step42376 : Forces 14 118 11 [3,1,0,0,10,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step80969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80970⟩, step80971⟩, True.intro⟩, True.intro⟩, step80972⟩, True.intro⟩, step80973⟩, True.intro⟩, step80974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80975 : Forces 14 118 12 [3,1,0,0,0,6,10,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step80976 : Forces 14 118 12 [3,1,11,0,0,6,10,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a2a525025271e68841842082102),(1428,p 0x5ad629291a2108)] ?_
  decide +kernel

theorem step80977 : Forces 14 118 12 [3,1,0,11,0,6,10,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cb4a0524e292626414834618830c2),(139,p 0x366ad46cb4a0524e252622394824418820c2),(972,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step129094 : Forces 14 118 13 [3,1,0,0,11,6,10,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129095 : Forces 14 118 13 [3,1,12,0,11,6,10,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step129096 : Forces 14 118 13 [3,1,0,12,11,6,10,9,0,8,0,5,2] [] Required := by
  refine priced 4998 [(156,p 0xd9ab51b352816938a498524a3c718830c2),(469,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129097 : Forces 14 118 13 [3,1,0,0,11,6,10,9,12,8,0,5,2] [] Required := by
  refine priced 9999 [(408,p 0x366ad4356916b40f34618828c2),(816,p 0x1b356a16b48d24418820c2),(205,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step129098 : Forces 14 118 13 [3,1,0,0,11,6,10,9,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80978 : Forces 14 118 12 [3,1,0,0,11,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129095⟩, step129096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129097⟩, True.intro⟩, step129098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80979 : Forces 14 118 12 [3,1,0,0,0,6,10,9,11,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step80980 : Forces 14 118 12 [3,1,0,0,0,6,10,9,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step42377 : Forces 14 118 11 [3,1,0,0,0,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step80975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80976⟩, step80977⟩, step80978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80979⟩, True.intro⟩, step80980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42378 : Forces 14 118 11 [3,1,0,0,0,6,0,9,10,8,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad235682a51cc4cf34618830c2),(555,p 0x1b356a2641cc3cb24418820c2)] ?_
  decide +kernel

theorem step42379 : Forces 14 118 11 [3,1,0,0,0,6,0,9,0,8,10,5,2] [] Required := by
  refine priced 10000 [(909,p 0x1729282641cc3cd24418820c2),(455,p 0x1729282641cc3cd24418818c2),(454,p 0x1529282241cc34d24418818c2)] ?_
  decide +kernel

theorem step22484 : Forces 14 118 10 [3,1,0,0,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step42373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42374⟩, step42375⟩, step42376⟩, True.intro⟩, step42377⟩, True.intro⟩, step42378⟩, True.intro⟩, step42379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42380 : Forces 14 118 11 [3,1,0,0,0,6,0,0,9,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step42381 : Forces 14 118 11 [3,1,10,0,0,6,0,0,9,8,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x6cd5a86ad26d528e62278c41862083102),(454,p 0x6cd5a85ad255320e61e68841842082102),(455,p 0x5ad644f1ce61a2108),(454,p 0x5ad644f1ce6162108),(455,p 0x16b5911ce7162108)] ?_
  decide +kernel

theorem step42382 : Forces 14 118 11 [3,1,0,10,0,6,0,0,9,8,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd5a86ad25d528e622394834618830c2),(555,p 0x6cd5a862d255324e61e314824418820c2)] ?_
  decide +kernel

theorem step80981 : Forces 14 118 12 [3,1,0,0,10,6,0,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step80982 : Forces 14 118 12 [3,1,11,0,10,6,0,0,9,8,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x366ad435692ea92730839478c41862083102),(2308,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step80983 : Forces 14 118 12 [3,1,0,11,10,6,0,0,9,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step80984 : Forces 14 118 12 [3,1,0,0,10,6,11,0,9,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step80985 : Forces 14 118 12 [3,1,0,0,10,6,0,11,9,8,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step80986 : Forces 14 118 12 [3,1,0,0,10,6,0,0,9,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step42383 : Forces 14 118 11 [3,1,0,0,10,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step80981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80982⟩, step80983⟩, True.intro⟩, True.intro⟩, step80984⟩, step80985⟩, True.intro⟩, True.intro⟩, step80986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80987 : Forces 14 118 12 [3,1,0,0,0,6,10,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step80988 : Forces 14 118 12 [3,1,11,0,0,6,10,0,9,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step80989 : Forces 14 118 12 [3,1,0,11,0,6,10,0,9,8,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x366ad435692a520e290622394834618828c2),(312,p 0x366ad435692a520e25062239482c518828c2),(312,p 0x366ad42d692a4a0e25061e314824418820c2),(313,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80990 : Forces 14 118 12 [3,1,0,0,11,6,10,0,9,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step80991 : Forces 14 118 12 [3,1,0,0,0,6,10,11,9,8,0,5,2] [] Required := by
  refine priced 10000 [(465,p 0xd9ab50d5a45ad04cf34618828c2),(698,p 0x6cd5a85ad23cd24418820c2),(116,p 0x6ad63491c318818c2),(116,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step80992 : Forces 14 118 12 [3,1,0,0,0,6,10,0,9,8,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step42384 : Forces 14 118 11 [3,1,0,0,0,6,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step80987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80988⟩, step80989⟩, step80990⟩, True.intro⟩, True.intro⟩, step80991⟩, True.intro⟩, True.intro⟩, step80992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42385 : Forces 14 118 11 [3,1,0,0,0,6,0,10,9,8,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad235682a51cc4cf34618830c2),(555,p 0x1b356a2641cc3cb24418820c2)] ?_
  decide +kernel

theorem step42386 : Forces 14 118 11 [3,1,0,0,0,6,0,0,9,8,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step22485 : Forces 14 118 10 [3,1,0,0,0,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step42380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42381⟩, step42382⟩, step42383⟩, True.intro⟩, step42384⟩, step42385⟩, True.intro⟩, True.intro⟩, step42386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22486 : Forces 14 118 10 [3,1,0,0,0,6,0,0,0,8,9,5,2] [] Required := by
  refine priced 10001 [(476,p 0x36aa241cc3cd24418820c2),(953,p 0x2e9a241cc3cd24318818c2),(476,p 0x2e9a239cc34d24318818c2),(476,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118
