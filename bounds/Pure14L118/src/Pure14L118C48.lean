import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12672 : Forces 14 118 10 [1,5,8,0,0,0,0,2,0,0,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a278c41852082902),(2,p 0x1b6d529282689e68841842082102),(2,p 0x1b55325282279a2108)] ?_
  decide +kernel

theorem step12673 : Forces 14 118 10 [1,5,8,9,0,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 10001 [(385,p 0xdb6b94941345118a40a51852882942),(384,p 0x6db5ca4a09a278c520528c2944),(385,p 0x1b6d529282289a2948),(384,p 0x6d54c94a089e314a),(1154,p 0x5d54c94a089a294a),(770,p 0x1525291a294a)] ?_
  decide +kernel

theorem step23740 : Forces 14 118 11 [1,5,8,0,9,0,0,2,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step23741 : Forces 14 118 11 [1,5,8,10,9,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step44417 : Forces 14 118 12 [1,5,8,0,9,10,0,2,0,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step44418 : Forces 14 118 12 [1,5,8,11,9,10,0,2,0,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step44419 : Forces 14 118 12 [1,5,8,0,9,10,11,2,0,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step44420 : Forces 14 118 12 [1,5,8,0,9,10,0,2,11,0,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step83229 : Forces 14 118 13 [1,5,8,0,9,10,0,2,0,11,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83230 : Forces 14 118 13 [1,5,8,12,9,10,0,2,0,11,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83231 : Forces 14 118 13 [1,5,8,0,9,10,12,2,0,11,0,4,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step83232 : Forces 14 118 13 [1,5,8,0,9,10,0,2,12,11,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step83233 : Forces 14 118 13 [1,5,8,0,9,10,0,2,0,11,12,4,3] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step44421 : Forces 14 118 12 [1,5,8,0,9,10,0,2,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step83229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83230⟩, True.intro⟩, True.intro⟩, step83231⟩, True.intro⟩, step83232⟩, True.intro⟩, step83233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44422 : Forces 14 118 12 [1,5,8,0,9,10,0,2,0,0,11,4,3] [] Required := by
  refine priced 8 [(1,p 0xdaa525044839858841842082102),(2,p 0x2a992940839c2108)] ?_
  decide +kernel

theorem step23742 : Forces 14 118 11 [1,5,8,0,9,10,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step44417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44418⟩, True.intro⟩, True.intro⟩, step44419⟩, True.intro⟩, step44420⟩, step44421⟩, step44422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23743 : Forces 14 118 11 [1,5,8,0,9,0,10,2,0,0,0,4,3] [] Required := by
  refine priced 9999 [(333,p 0x6db54a4a0524e4c831468a41852082902),(1000,p 0x6d954a4a04a4e44831458a41842082102),(1000,p 0xdaa99294063182108),(334,p 0x154c94a0318c)] ?_
  decide +kernel

theorem step23744 : Forces 14 118 11 [1,5,8,0,9,0,0,2,10,0,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x6db35491aa4154c831468c41862083102),(1,p 0x6d7294914a41344631458a41842082102),(2,p 0xc94a5113463142108),(1,p 0x294a22318c)] ?_
  decide +kernel

theorem step44423 : Forces 14 118 12 [1,5,8,0,9,0,0,2,0,10,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step44424 : Forces 14 118 12 [1,5,8,11,9,0,0,2,0,10,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step83234 : Forces 14 118 13 [1,5,8,0,9,11,0,2,0,10,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83235 : Forces 14 118 13 [1,5,8,12,9,11,0,2,0,10,0,4,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step83236 : Forces 14 118 13 [1,5,8,0,9,11,12,2,0,10,0,4,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step83237 : Forces 14 118 13 [1,5,8,0,9,11,0,2,12,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step83238 : Forces 14 118 13 [1,5,8,0,9,11,0,2,0,10,12,4,3] [] Required := by
  refine priced 10001 [(1765,p 0x2a525044839858841842082102),(588,p 0x2a4a504473982108),(588,p 0x992940839c2108)] ?_
  decide +kernel

theorem step44425 : Forces 14 118 12 [1,5,8,0,9,11,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step83234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83235⟩, True.intro⟩, True.intro⟩, step83236⟩, True.intro⟩, step83237⟩, True.intro⟩, step83238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44426 : Forces 14 118 12 [1,5,8,0,9,0,11,2,0,10,0,4,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step44427 : Forces 14 118 12 [1,5,8,0,9,0,0,2,11,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step44428 : Forces 14 118 12 [1,5,8,0,9,0,0,2,0,10,11,4,3] [] Required := by
  refine priced 9999 [(769,p 0xb94941344731468a41842082102),(769,p 0xa94941344631458841842082102),(770,p 0x264a504463182108)] ?_
  decide +kernel

theorem step23745 : Forces 14 118 11 [1,5,8,0,9,0,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step44423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44424⟩, True.intro⟩, step44425⟩, step44426⟩, True.intro⟩, step44427⟩, True.intro⟩, step44428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23746 : Forces 14 118 11 [1,5,8,0,9,0,0,2,0,0,10,4,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step12674 : Forces 14 118 10 [1,5,8,0,9,0,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23741⟩, True.intro⟩, step23742⟩, step23743⟩, True.intro⟩, step23744⟩, step23745⟩, step23746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23747 : Forces 14 118 11 [1,5,8,0,0,9,0,2,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step23748 : Forces 14 118 11 [1,5,8,10,0,9,0,2,0,0,0,4,3] [] Required := by
  refine priced 5001 [(435,p 0x6d754a4a0990730d18a40a51852882942),(217,p 0xdaea94941320e61a2948),(435,p 0xdaea94941120e61a2948)] ?_
  decide +kernel

theorem step44429 : Forces 14 118 12 [1,5,8,0,10,9,0,2,0,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step44430 : Forces 14 118 12 [1,5,8,11,10,9,0,2,0,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step44431 : Forces 14 118 12 [1,5,8,0,10,9,11,2,0,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step44432 : Forces 14 118 12 [1,5,8,0,10,9,0,2,11,0,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step83239 : Forces 14 118 13 [1,5,8,0,10,9,0,2,0,11,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83240 : Forces 14 118 13 [1,5,8,12,10,9,0,2,0,11,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83241 : Forces 14 118 13 [1,5,8,0,10,9,12,2,0,11,0,4,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step83242 : Forces 14 118 13 [1,5,8,0,10,9,0,2,12,11,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step83243 : Forces 14 118 13 [1,5,8,0,10,9,0,2,0,11,12,4,3] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step44433 : Forces 14 118 12 [1,5,8,0,10,9,0,2,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step83239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83240⟩, True.intro⟩, True.intro⟩, step83241⟩, True.intro⟩, step83242⟩, True.intro⟩, step83243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44434 : Forces 14 118 12 [1,5,8,0,10,9,0,2,0,0,11,4,3] [] Required := by
  refine priced 8 [(1,p 0xdaa525044839858841842082102),(2,p 0x2a992940839c2108)] ?_
  decide +kernel

theorem step23749 : Forces 14 118 11 [1,5,8,0,10,9,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step44429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44430⟩, True.intro⟩, True.intro⟩, step44431⟩, True.intro⟩, step44432⟩, step44433⟩, step44434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23750 : Forces 14 118 11 [1,5,8,0,0,9,10,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(351,p 0x6db54a4a0524e25262268a41852082902),(877,p 0x36daa525025271e68841842082102),(877,p 0x1b55325281a2108),(702,p 0x5532528162108)] ?_
  decide +kernel

theorem step23751 : Forces 14 118 11 [1,5,8,0,0,9,0,2,10,0,0,4,3] [] Required := by
  refine priced 10001 [(448,p 0x6db35491aa41528e62688c41862083102),(149,p 0x6db35491aa41524e62268c41852082902),(224,p 0x6d5294914a41320e61a58841842082102),(522,p 0x36529420e7162108),(75,p 0x2e529420e7162108),(522,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step44435 : Forces 14 118 12 [1,5,8,0,0,9,0,2,0,10,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step44436 : Forces 14 118 12 [1,5,8,11,0,9,0,2,0,10,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step83244 : Forces 14 118 13 [1,5,8,0,11,9,0,2,0,10,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83245 : Forces 14 118 13 [1,5,8,12,11,9,0,2,0,10,0,4,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step83246 : Forces 14 118 13 [1,5,8,0,11,9,12,2,0,10,0,4,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step83247 : Forces 14 118 13 [1,5,8,0,11,9,0,2,12,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step83248 : Forces 14 118 13 [1,5,8,0,11,9,0,2,0,10,12,4,3] [] Required := by
  refine priced 10001 [(1765,p 0x2a525044839858841842082102),(588,p 0x2a4a504473982108),(588,p 0x992940839c2108)] ?_
  decide +kernel

theorem step44437 : Forces 14 118 12 [1,5,8,0,11,9,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step83244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83245⟩, True.intro⟩, True.intro⟩, step83246⟩, True.intro⟩, step83247⟩, True.intro⟩, step83248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44438 : Forces 14 118 12 [1,5,8,0,0,9,11,2,0,10,0,4,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step44439 : Forces 14 118 12 [1,5,8,0,0,9,0,2,11,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step44440 : Forces 14 118 12 [1,5,8,0,0,9,0,2,0,10,11,4,3] [] Required := by
  refine priced 10001 [(588,p 0xb94941320e61e68841842082102),(588,p 0xb94941120e61a58841842082102),(589,p 0xa94941120e61a58841842082102),(588,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step23752 : Forces 14 118 11 [1,5,8,0,0,9,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step44435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44436⟩, step44437⟩, True.intro⟩, step44438⟩, True.intro⟩, step44439⟩, True.intro⟩, step44440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23753 : Forces 14 118 11 [1,5,8,0,0,9,0,2,0,0,10,4,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step12675 : Forces 14 118 10 [1,5,8,0,0,9,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23748⟩, step23749⟩, True.intro⟩, step23750⟩, True.intro⟩, step23751⟩, step23752⟩, step23753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12676 : Forces 14 118 10 [1,5,8,0,0,0,9,2,0,0,0,4,3] [] Required := by
  refine priced 9999 [(1176,p 0xdb6a94940a49c9a268a41842082102),(589,p 0x1b5494a46962108),(1176,p 0x5d52529162108)] ?_
  decide +kernel

theorem step12677 : Forces 14 118 10 [1,5,8,0,0,0,0,2,9,0,0,4,3] [] Required := by
  refine priced 9998 [(294,p 0xdb66a9235482aaa688c41862083102),(294,p 0xdb66a9235482a9a668c41862083102),(294,p 0xdae529229482689a58841842082102),(883,p 0x19294a226962108)] ?_
  decide +kernel

theorem step23754 : Forces 14 118 11 [1,5,8,0,0,0,0,2,0,9,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step23755 : Forces 14 118 11 [1,5,8,10,0,0,0,2,0,9,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8a94941544f18a40a51852882942),(666,p 0xd9ab51529282689e3148),(667,p 0x1ab5952928226962948)] ?_
  decide +kernel

theorem step44441 : Forces 14 118 12 [1,5,8,0,10,0,0,2,0,9,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step44442 : Forces 14 118 12 [1,5,8,11,10,0,0,2,0,9,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step83249 : Forces 14 118 13 [1,5,8,0,10,11,0,2,0,9,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83250 : Forces 14 118 13 [1,5,8,12,10,11,0,2,0,9,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83251 : Forces 14 118 13 [1,5,8,0,10,11,12,2,0,9,0,4,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step83252 : Forces 14 118 13 [1,5,8,0,10,11,0,2,12,9,0,4,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step83253 : Forces 14 118 13 [1,5,8,0,10,11,0,2,0,9,12,4,3] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step44443 : Forces 14 118 12 [1,5,8,0,10,11,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step83249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83250⟩, True.intro⟩, True.intro⟩, step83251⟩, True.intro⟩, step83252⟩, True.intro⟩, step83253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44444 : Forces 14 118 12 [1,5,8,0,10,0,11,2,0,9,0,4,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step44445 : Forces 14 118 12 [1,5,8,0,10,0,0,2,11,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step44446 : Forces 14 118 12 [1,5,8,0,10,0,0,2,0,9,11,4,3] [] Required := by
  refine priced 9999 [(769,p 0xb94941344731468a41842082102),(769,p 0xa94941344631458841842082102),(770,p 0x264a504463182108)] ?_
  decide +kernel

theorem step23756 : Forces 14 118 11 [1,5,8,0,10,0,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step44441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44442⟩, True.intro⟩, step44443⟩, step44444⟩, True.intro⟩, step44445⟩, True.intro⟩, step44446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44447 : Forces 14 118 12 [1,5,8,0,0,10,0,2,0,9,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step44448 : Forces 14 118 12 [1,5,8,11,0,10,0,2,0,9,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step83254 : Forces 14 118 13 [1,5,8,0,11,10,0,2,0,9,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83255 : Forces 14 118 13 [1,5,8,12,11,10,0,2,0,9,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83256 : Forces 14 118 13 [1,5,8,0,11,10,12,2,0,9,0,4,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step83257 : Forces 14 118 13 [1,5,8,0,11,10,0,2,12,9,0,4,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step83258 : Forces 14 118 13 [1,5,8,0,11,10,0,2,0,9,12,4,3] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step44449 : Forces 14 118 12 [1,5,8,0,11,10,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step83254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83255⟩, True.intro⟩, True.intro⟩, step83256⟩, True.intro⟩, step83257⟩, True.intro⟩, step83258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44450 : Forces 14 118 12 [1,5,8,0,0,10,11,2,0,9,0,4,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step44451 : Forces 14 118 12 [1,5,8,0,0,10,0,2,11,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step44452 : Forces 14 118 12 [1,5,8,0,0,10,0,2,0,9,11,4,3] [] Required := by
  refine priced 10001 [(588,p 0xb94941320e61e68841842082102),(588,p 0xb94941120e61a58841842082102),(589,p 0xa94941120e61a58841842082102),(588,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step23757 : Forces 14 118 11 [1,5,8,0,0,10,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step44447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44448⟩, step44449⟩, True.intro⟩, step44450⟩, True.intro⟩, step44451⟩, True.intro⟩, step44452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23758 : Forces 14 118 11 [1,5,8,0,0,0,10,2,0,9,0,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8a94940949c89e68841842082102),(1428,p 0x5ad64c94a06962108)] ?_
  decide +kernel

theorem step23759 : Forces 14 118 11 [1,5,8,0,0,0,0,2,10,9,0,4,3] [] Required := by
  refine priced 49 [(1,p 0x6cd5a86ad235682eaa688c41862083102),(3,p 0x6cd5a86ad235682aaa668c41852082902),(1,p 0x226962108)] ?_
  decide +kernel

theorem step23760 : Forces 14 118 11 [1,5,8,0,0,0,0,2,0,9,10,4,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step12678 : Forces 14 118 10 [1,5,8,0,0,0,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step23754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23755⟩, step23756⟩, step23757⟩, step23758⟩, True.intro⟩, step23759⟩, True.intro⟩, step23760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12679 : Forces 14 118 10 [1,5,8,0,0,0,0,2,0,0,9,4,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step6012 : Forces 14 118 9 [1,5,8,0,0,0,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step12672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12673⟩, step12674⟩, step12675⟩, step12676⟩, True.intro⟩, step12677⟩, step12678⟩, step12679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12680 : Forces 14 118 10 [1,5,0,8,0,0,0,2,0,0,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step12681 : Forces 14 118 10 [1,5,9,8,0,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 33 [(1,p 0xdb6a94941344f18a40a51852882942),(3,p 0xdb6a94941344d14a40a51852882942),(1,p 0x1b6d529282689a2948),(1,p 0x6d54c94a089e314a),(2,p 0x154c94a089a294a)] ?_
  decide +kernel

theorem step12682 : Forces 14 118 10 [1,5,0,8,9,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 10001 [(215,p 0xdb6d9a94174c9314418834618830c2),(323,p 0xdb6d9894154c8314418834518828c2),(107,p 0xdb6c9694154c831441882c518828c2),(323,p 0xdb6a94941344831431882c518828c2),(107,p 0x1b553252822318c1c318818c2)] ?_
  decide +kernel

theorem step23761 : Forces 14 118 11 [1,5,0,8,0,9,0,2,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23762 : Forces 14 118 11 [1,5,10,8,0,9,0,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(1333,p 0x1b6d529282641cc3462902946),(667,p 0x1b55529282641cc3462902946)] ?_
  decide +kernel

theorem step23763 : Forces 14 118 11 [1,5,0,8,10,9,0,2,0,0,0,4,3] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(527,p 0x36daa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step23764 : Forces 14 118 11 [1,5,0,8,0,9,10,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(174,p 0x6db6cd4a05a4e292626494834618830c2),(87,p 0x6db54a4a04a4e25262239482c418820c2),(435,p 0x6db54a4a04a4e252622314824418820c2),(347,p 0x36daa525025271e314824418820c2),(435,p 0x36caa525025271e314824418820c2)] ?_
  decide +kernel

theorem step23765 : Forces 14 118 11 [1,5,0,8,0,9,0,2,10,0,0,4,3] [] Required := by
  refine priced 10005 [(556,p 0x6db35491aa41528e626414834618830c2),(555,p 0x6d7294914a41320e61a294824418820c2)] ?_
  decide +kernel

theorem step23766 : Forces 14 118 11 [1,5,0,8,0,9,0,2,0,10,0,4,3] [] Required := by
  refine priced 9996 [(74,p 0x6cd5a8d9a941928e626494834618830c2),(333,p 0x6cd5a8d9a941524e622414834618830c2),(37,p 0x6cd5a8a94941524e622314824418820c2),(741,p 0x6cd5a8a94941320e61e314824418820c2),(74,p 0x6cb5a8a94941320e61a294824418820c2)] ?_
  decide +kernel

theorem step44453 : Forces 14 118 12 [1,5,0,8,0,9,0,2,0,0,10,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step44454 : Forces 14 118 12 [1,5,11,8,0,9,0,2,0,0,10,4,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step44455 : Forces 14 118 12 [1,5,0,8,11,9,0,2,0,0,10,4,3] [] Required := by
  refine priced 10004 [(556,p 0x1b6cd4a0a92730939441c834618830c2),(555,p 0xdaa4a504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44456 : Forces 14 118 12 [1,5,0,8,0,9,11,2,0,0,10,4,3] [] Required := by
  refine priced 6 [(1,p 0x1b54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step44457 : Forces 14 118 12 [1,5,0,8,0,9,0,2,11,0,10,4,3] [] Required := by
  refine priced 10004 [(244,p 0x1b35491aa41524e626414834618830c2),(244,p 0x1b35491aa41524e626414834518828c2),(732,p 0x19294914a41320e61a314824418820c2),(243,p 0x10738529418c6)] ?_
  decide +kernel

theorem step44458 : Forces 14 118 12 [1,5,0,8,0,9,0,2,0,11,10,4,3] [] Required := by
  refine priced 50 [(2,p 0xd9a941524e622414834518828c2),(4,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step23767 : Forces 14 118 11 [1,5,0,8,0,9,0,2,0,0,10,4,3] [] Required := by
  refine splitGap ?_ step44453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44454⟩, True.intro⟩, step44455⟩, True.intro⟩, step44456⟩, True.intro⟩, step44457⟩, step44458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12683 : Forces 14 118 10 [1,5,0,8,0,9,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23762⟩, True.intro⟩, step23763⟩, True.intro⟩, step23764⟩, True.intro⟩, step23765⟩, step23766⟩, step23767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23768 : Forces 14 118 11 [1,5,0,8,0,0,9,2,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step23769 : Forces 14 118 11 [1,5,10,8,0,0,9,2,0,0,0,4,3] [] Required := by
  refine priced 303 [(6,p 0x6db54a4a0524e4d118a40a51852882942),(16,p 0x6db54a4a04a4e44f18a40a51852882942),(5,p 0xdb6a94940949c89e3148),(10,p 0xdb6a94940949c89a2948),(6,p 0xdb2a94940949c89a2948),(14,p 0xdaaa94940949c89a2948),(3,p 0x1b55325281e314a)] ?_
  decide +kernel

theorem step23770 : Forces 14 118 11 [1,5,0,8,10,0,9,2,0,0,0,4,3] [] Required := by
  refine priced 10002 [(69,p 0x6db6cd4a0524e4c831441882c518828c2),(764,p 0x6db64b4a0524e4c831441882c518828c2),(209,p 0x6db54a4a04a4e44831431882c518828c2),(208,p 0x6d54c94a0318c1c318818c2),(417,p 0x5ad6)] ?_
  decide +kernel

theorem step23771 : Forces 14 118 11 [1,5,0,8,0,10,9,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(174,p 0x6db6cd4a05a4e292626494834618830c2),(87,p 0x6db54a4a04a4e25262239482c418820c2),(435,p 0x6db54a4a04a4e252622314824418820c2),(347,p 0x36daa525025271e314824418820c2),(435,p 0x36caa525025271e314824418820c2)] ?_
  decide +kernel

theorem step23772 : Forces 14 118 11 [1,5,0,8,0,0,9,2,10,0,0,4,3] [] Required := by
  refine priced 10001 [(175,p 0x6db35491aa40b51caa6494834618830c2),(527,p 0x6db354918a40a51c9a239482c518828c2),(526,p 0x1b54a52489a294824418820c2),(351,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step23773 : Forces 14 118 11 [1,5,0,8,0,0,9,2,0,10,0,4,3] [] Required := by
  refine priced 10002 [(57,p 0x6cd5a8d9a940b49caa6414834518828c2),(85,p 0x6cd5a8d9a940b49c9a239482c518828c2),(425,p 0x6cd5a8b96940a49c9a239482c518828c2),(85,p 0x6cd5a8b96940a49c8a231482c518828c2),(679,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step23774 : Forces 14 118 11 [1,5,0,8,0,0,9,2,0,0,10,4,3] [] Required := by
  refine priced 10001 [(250,p 0x36d98940a49c9a241482c518828c2),(667,p 0x36a94940949c8a231482c418820c2),(83,p 0x36a94940949c89e31482c418820c2),(167,p 0x36a94940949c89e314824418820c2),(83,p 0x36a94940949c89a294824418820c2),(1000,p 0xaa64a5034529418c6)] ?_
  decide +kernel

theorem step12684 : Forces 14 118 10 [1,5,0,8,0,0,9,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23769⟩, True.intro⟩, step23770⟩, step23771⟩, True.intro⟩, True.intro⟩, step23772⟩, step23773⟩, step23774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12685 : Forces 14 118 10 [1,5,0,8,0,0,0,2,9,0,0,4,3] [] Required := by
  refine priced 9999 [(169,p 0xdb66a9235482a9a6414834618830c2),(424,p 0xdb66a9235482a9a6414834518828c2),(85,p 0xdb2529229482689a314824418820c2),(424,p 0xdae529229482689a294824418820c2),(169,p 0x1b294a22696294824318818c2),(254,p 0xb5ac318c)] ?_
  decide +kernel

theorem step12686 : Forces 14 118 10 [1,5,0,8,0,0,0,2,0,9,0,4,3] [] Required := by
  refine priced 9999 [(152,p 0xd9ab51b35282aaa6414834618830c2),(272,p 0xd9ab51b35282a9a2414834518828c2),(91,p 0xd9ab51529282a8a231482c518828c2),(273,p 0xd9ab51529282689e31482c418820c2),(182,p 0xd9ab51529282689e314824418820c2),(272,p 0xd9ab51529282689a314824418820c2)] ?_
  decide +kernel

theorem step23775 : Forces 14 118 11 [1,5,0,8,0,0,0,2,0,0,9,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step23776 : Forces 14 118 11 [1,5,10,8,0,0,0,2,0,0,9,4,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step44459 : Forces 14 118 12 [1,5,0,8,10,0,0,2,0,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step44460 : Forces 14 118 12 [1,5,11,8,10,0,0,2,0,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44461 : Forces 14 118 12 [1,5,0,8,10,11,0,2,0,0,9,4,3] [] Required := by
  refine priced 10001 [(526,p 0x1b6cd4a0a92730939441c834618830c2),(527,p 0xdaa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step44462 : Forces 14 118 12 [1,5,0,8,10,0,11,2,0,0,9,4,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step44463 : Forces 14 118 12 [1,5,0,8,10,0,0,2,11,0,9,4,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step44464 : Forces 14 118 12 [1,5,0,8,10,0,0,2,0,11,9,4,3] [] Required := by
  refine priced 10000 [(115,p 0xd9a94154c831441882c518828c2),(230,p 0xd9a941544831431882c518828c2),(1149,p 0xa949413447314318824418820c2)] ?_
  decide +kernel

theorem step23777 : Forces 14 118 11 [1,5,0,8,10,0,0,2,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step44459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44460⟩, True.intro⟩, True.intro⟩, step44461⟩, step44462⟩, True.intro⟩, step44463⟩, step44464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44465 : Forces 14 118 12 [1,5,0,8,0,10,0,2,0,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step44466 : Forces 14 118 12 [1,5,11,8,0,10,0,2,0,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44467 : Forces 14 118 12 [1,5,0,8,11,10,0,2,0,0,9,4,3] [] Required := by
  refine priced 10001 [(526,p 0x1b6cd4a0a92730939441c834618830c2),(527,p 0xdaa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step44468 : Forces 14 118 12 [1,5,0,8,0,10,11,2,0,0,9,4,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step44469 : Forces 14 118 12 [1,5,0,8,0,10,0,2,11,0,9,4,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step44470 : Forces 14 118 12 [1,5,0,8,0,10,0,2,0,11,9,4,3] [] Required := by
  refine priced 50 [(2,p 0xd9a941524e622414834518828c2),(4,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step23778 : Forces 14 118 11 [1,5,0,8,0,10,0,2,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step44465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44466⟩, True.intro⟩, step44467⟩, True.intro⟩, step44468⟩, True.intro⟩, step44469⟩, step44470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23779 : Forces 14 118 11 [1,5,0,8,0,0,10,2,0,0,9,4,3] [] Required := by
  refine priced 10001 [(250,p 0x36d98940a49c9a241482c518828c2),(667,p 0x36a94940949c8a231482c418820c2),(83,p 0x36a94940949c89e31482c418820c2),(167,p 0x36a94940949c89e314824418820c2),(83,p 0x36a94940949c89a294824418820c2),(1000,p 0xaa64a5034529418c6)] ?_
  decide +kernel

theorem step23780 : Forces 14 118 11 [1,5,0,8,0,0,0,2,10,0,9,4,3] [] Required := by
  refine priced 10003 [(667,p 0x366a9235482a9a2394834518828c2),(222,p 0x32529229482689a31482c418820c2),(222,p 0x294a2269a294824318818c2),(889,p 0x1134529418c6)] ?_
  decide +kernel

theorem step23781 : Forces 14 118 11 [1,5,0,8,0,0,0,2,0,10,9,4,3] [] Required := by
  refine priced 9999 [(133,p 0x1b35282e9a241482c518828c2),(400,p 0x172d282689e314824418820c2),(667,p 0x1529282689e314824418820c2),(400,p 0x1529282689a314824418820c2)] ?_
  decide +kernel

theorem step12687 : Forces 14 118 10 [1,5,0,8,0,0,0,2,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step23775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23776⟩, True.intro⟩, step23777⟩, step23778⟩, step23779⟩, True.intro⟩, step23780⟩, step23781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6013 : Forces 14 118 9 [1,5,0,8,0,0,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step12680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12681⟩, True.intro⟩, step12682⟩, step12683⟩, step12684⟩, True.intro⟩, step12685⟩, step12686⟩, step12687⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
