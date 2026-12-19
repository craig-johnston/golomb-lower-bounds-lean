import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2591 : Forces 14 118 8 [1,0,4,0,0,0,0,6,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5055344f1883162882),(2,p 0x36daa52504d13cd1083122082),(2,p 0xdaa99294113cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2592 : Forces 14 118 8 [1,7,4,0,0,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 10002 [(244,p 0x1b6d72928268a268c41852082902),(976,p 0x1b6d529282689e58a41842082102),(487,p 0x6d55494a089e6922106),(244,p 0x1955325281e69a2108),(488,p 0x1755325281e6962108),(244,p 0x5494a479a294a),(488,p 0x1525291a294a)] ?_
  decide +kernel

theorem step2593 : Forces 14 118 8 [1,0,4,7,0,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 10001 [(481,p 0x1b6db2d282a9a2394818a3162882),(288,p 0x1b6d529282689e314814a3122082),(385,p 0xdb6a94941344f18a4122082),(288,p 0xdaaa9294113cd14a4122082),(96,p 0x36aa64a5044f18a50e1882)] ?_
  decide +kernel

theorem step6189 : Forces 14 118 9 [1,0,4,0,7,0,0,6,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step24451 : Forces 14 118 11 [1,8,4,0,7,0,0,6,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step24452 : Forces 14 118 11 [1,8,4,10,7,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step45260 : Forces 14 118 12 [1,8,4,0,7,10,0,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step45261 : Forces 14 118 12 [1,8,4,11,7,10,0,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step45262 : Forces 14 118 12 [1,8,4,0,7,10,11,6,0,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step45263 : Forces 14 118 12 [1,8,4,0,7,10,0,6,11,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step159852 : Forces 14 118 15 [1,8,4,0,7,10,0,6,0,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step159853 : Forces 14 118 15 [1,8,4,14,7,10,0,6,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step159854 : Forces 14 118 15 [1,8,4,0,7,10,14,6,0,11,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8a94940949c68c41852082902),(1667,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173348 : Forces 14 118 16 [1,8,4,0,7,10,0,6,14,11,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step173349 : Forces 14 118 16 [1,8,4,15,7,10,0,6,14,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step173350 : Forces 14 118 16 [1,8,4,0,7,10,15,6,14,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step173351 : Forces 14 118 16 [1,8,4,0,7,10,0,6,14,11,15,2,3] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step159855 : Forces 14 118 15 [1,8,4,0,7,10,0,6,14,11,0,2,3] [] Required := by
  refine splitGap ?_ step173348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173349⟩, True.intro⟩, True.intro⟩, step173350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159856 : Forces 14 118 15 [1,8,4,0,7,10,0,6,0,11,14,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step131307 : Forces 14 118 14 [1,8,4,0,7,10,0,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step159852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159853⟩, True.intro⟩, True.intro⟩, step159854⟩, True.intro⟩, step159855⟩, True.intro⟩, step159856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83798 : Forces 14 118 13 [1,8,4,0,7,10,0,6,0,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step131307
  decide +kernel

theorem step45264 : Forces 14 118 12 [1,8,4,0,7,10,0,6,0,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step83798
  decide +kernel

theorem step45265 : Forces 14 118 12 [1,8,4,0,7,10,0,6,0,0,11,2,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step24453 : Forces 14 118 11 [1,8,4,0,7,10,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45261⟩, True.intro⟩, True.intro⟩, step45262⟩, True.intro⟩, step45263⟩, step45264⟩, step45265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24454 : Forces 14 118 11 [1,8,4,0,7,0,10,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(588,p 0x6db64a4a0524e4c831468c41852082902),(588,p 0x6db54a4a04a4e44731458a41842082102),(589,p 0x36aa64a503463142108),(588,p 0x5494a4318c)] ?_
  decide +kernel

theorem step24455 : Forces 14 118 11 [1,8,4,0,7,0,0,6,10,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x6db314914a4154c831468c41852082902),(1429,p 0xdaa529244d18c5122106),(714,p 0x294a1e318c)] ?_
  decide +kernel

theorem step45266 : Forces 14 118 12 [1,8,4,0,7,0,0,6,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step45267 : Forces 14 118 12 [1,8,4,11,7,0,0,6,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step159857 : Forces 14 118 15 [1,8,4,0,7,11,0,6,0,10,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step159858 : Forces 14 118 15 [1,8,4,14,7,11,0,6,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step159859 : Forces 14 118 15 [1,8,4,0,7,11,14,6,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c58a41842082102)] ?_
  decide +kernel

theorem step173352 : Forces 14 118 16 [1,8,4,0,7,11,0,6,14,10,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step173353 : Forces 14 118 16 [1,8,4,15,7,11,0,6,14,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step180465 : Forces 14 118 17 [1,8,4,0,7,11,15,6,14,10,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180466 : Forces 14 118 17 [1,8,4,16,7,11,15,6,14,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step180467 : Forces 14 118 17 [1,8,4,0,7,11,15,6,14,10,16,2,3] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step173354 : Forces 14 118 16 [1,8,4,0,7,11,15,6,14,10,0,2,3] [] Required := by
  refine splitGap ?_ step180465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173355 : Forces 14 118 16 [1,8,4,0,7,11,0,6,14,10,15,2,3] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step159860 : Forces 14 118 15 [1,8,4,0,7,11,0,6,14,10,0,2,3] [] Required := by
  refine splitGap ?_ step173352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173353⟩, True.intro⟩, True.intro⟩, step173354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159861 : Forces 14 118 15 [1,8,4,0,7,11,0,6,0,10,14,2,3] [] Required := by
  refine priced 10 [(1,p 0x64a4a0990730839468c41852082902),(3,p 0x94a439ce)] ?_
  decide +kernel

theorem step131308 : Forces 14 118 14 [1,8,4,0,7,11,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step159857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159858⟩, True.intro⟩, True.intro⟩, step159859⟩, True.intro⟩, step159860⟩, True.intro⟩, step159861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83799 : Forces 14 118 13 [1,8,4,0,7,11,0,6,0,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step131308
  decide +kernel

theorem step45268 : Forces 14 118 12 [1,8,4,0,7,11,0,6,0,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step83799
  decide +kernel

theorem step45269 : Forces 14 118 12 [1,8,4,0,7,0,11,6,0,10,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step45270 : Forces 14 118 12 [1,8,4,0,7,0,0,6,11,10,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468c41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step45271 : Forces 14 118 12 [1,8,4,0,7,0,0,6,0,10,11,2,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step24456 : Forces 14 118 11 [1,8,4,0,7,0,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step45266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45267⟩, True.intro⟩, step45268⟩, step45269⟩, True.intro⟩, step45270⟩, True.intro⟩, step45271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24457 : Forces 14 118 11 [1,8,4,0,7,0,0,6,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step13047 : Forces 14 118 10 [1,8,4,0,7,0,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24452⟩, True.intro⟩, step24453⟩, step24454⟩, True.intro⟩, step24455⟩, step24456⟩, step24457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6190 : Forces 14 118 9 [1,8,4,0,7,0,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13047
  decide +kernel

theorem step6191 : Forces 14 118 9 [1,0,4,8,7,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13048 : Forces 14 118 10 [1,0,4,0,7,8,0,6,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step45272 : Forces 14 118 12 [1,9,4,0,7,8,0,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step45273 : Forces 14 118 12 [1,9,4,11,7,8,0,6,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step45274 : Forces 14 118 12 [1,9,4,0,7,8,11,6,0,0,0,2,3] [] Required := by
  refine priced 10002 [(714,p 0x1b6d5292814938949868a41842082102),(715,p 0xdb6a94940949c58a41842082102),(357,p 0x6d54c94a02108),(357,p 0x5d54c94a02108)] ?_
  decide +kernel

theorem step45275 : Forces 14 118 12 [1,9,4,0,7,8,0,6,11,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x36d9aa48d520a92730939478c41862083102),(357,p 0x3652944473982108),(358,p 0x2e52944473982108)] ?_
  decide +kernel

theorem step83800 : Forces 14 118 13 [1,9,4,0,7,8,0,6,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83801 : Forces 14 118 13 [1,9,4,12,7,8,0,6,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83802 : Forces 14 118 13 [1,9,4,0,7,8,12,6,0,11,0,2,3] [] Required := by
  refine priced 10002 [(1333,p 0x6cd5a8a94940949c68a41842082102),(334,p 0xd9ab5152928122106),(2000,p 0x4a52)] ?_
  decide +kernel

theorem step83803 : Forces 14 118 13 [1,9,4,0,7,8,0,6,12,11,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83804 : Forces 14 118 13 [1,9,4,0,7,8,0,6,0,11,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step45276 : Forces 14 118 12 [1,9,4,0,7,8,0,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step83800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83801⟩, True.intro⟩, True.intro⟩, step83802⟩, True.intro⟩, step83803⟩, True.intro⟩, step83804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45277 : Forces 14 118 12 [1,9,4,0,7,8,0,6,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step24458 : Forces 14 118 11 [1,9,4,0,7,8,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45273⟩, True.intro⟩, True.intro⟩, step45274⟩, True.intro⟩, step45275⟩, step45276⟩, step45277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13049 : Forces 14 118 10 [1,9,4,0,7,8,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step24458
  decide +kernel

theorem step13050 : Forces 14 118 10 [1,0,4,9,7,8,0,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13051 : Forces 14 118 10 [1,0,4,0,7,8,9,6,0,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step13052 : Forces 14 118 10 [1,0,4,0,7,8,0,6,9,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step13053 : Forces 14 118 10 [1,0,4,0,7,8,0,6,0,9,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x6cd5a8d9a941528e612728f1c831a3082),(404,p 0x6cd5a8a94941320e610728d1483122082),(101,p 0x6cd5a8a94941120e60e728b10830e1882),(252,p 0x366ad45494a088e730910830e1882)] ?_
  decide +kernel

theorem step13054 : Forces 14 118 10 [1,0,4,0,7,8,0,6,0,0,9,2,3] [] Required := by
  refine priced 10000 [(143,p 0x36d9a941524e610728f1883162882),(214,p 0x36d96941524e610728f1883162882),(143,p 0x36d96941524e610728d1883162882),(357,p 0x36c94941320e610728d1883162882),(143,p 0x36a92941120e60e728b10830e1882),(643,p 0x55325282239cc10840e1882)] ?_
  decide +kernel

theorem step6192 : Forces 14 118 9 [1,0,4,0,7,8,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13049⟩, True.intro⟩, step13050⟩, True.intro⟩, True.intro⟩, step13051⟩, True.intro⟩, step13052⟩, step13053⟩, step13054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6193 : Forces 14 118 9 [1,0,4,0,7,0,8,6,0,0,0,2,3] [] Required := by
  refine priced 10000 [(385,p 0xdb6d94940a49c990628d1883162882),(384,p 0xdb6c94940a49c990628d1483162882),(385,p 0xdb6a94940949c890628b1483122082),(384,p 0x1b55325281e318a10840e1882)] ?_
  decide +kernel

theorem step6194 : Forces 14 118 9 [1,0,4,0,7,0,0,6,8,0,0,2,3] [] Required := by
  refine priced 10002 [(152,p 0xdb66a9235482a992628d1883162882),(757,p 0xdb66a9229482a992628d1883162882),(227,p 0x1b294a2268c628b10830e1882),(228,p 0x6ca52889a318a10840e1882)] ?_
  decide +kernel

theorem step6195 : Forces 14 118 9 [1,0,4,0,7,0,0,6,0,8,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a990628d1883162882),(1,p 0xd9ab515292826890628b1483122082),(1,p 0x18c60a1082)] ?_
  decide +kernel

theorem step6196 : Forces 14 118 9 [1,0,4,0,7,0,0,6,0,0,8,2,3] [] Required := by
  refine priced 10000 [(669,p 0x6db2d282a990628f1883162882),(70,p 0x6d525282688e628d1483162882),(317,p 0x6d525282278c628b10830e1882),(176,p 0x55325282278c628b10830e1882),(353,p 0x154c94a089e318a10840e1882),(176,p 0x154c94a089a318a10840e1882)] ?_
  decide +kernel

theorem step2594 : Forces 14 118 8 [1,0,4,0,7,0,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6190⟩, True.intro⟩, step6191⟩, True.intro⟩, step6192⟩, step6193⟩, True.intro⟩, step6194⟩, step6195⟩, step6196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6197 : Forces 14 118 9 [1,0,4,0,0,7,0,6,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step24459 : Forces 14 118 11 [1,8,4,0,0,7,0,6,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step24460 : Forces 14 118 11 [1,8,4,10,0,7,0,6,0,0,0,2,3] [] Required := by
  refine priced 10002 [(30,p 0x6db6cd4a0a9473131ca40e51862883142),(31,p 0x6db6cb4a0a9473131ca40e51862883142),(427,p 0x6db6ca4a0a92731118a40c51852882942),(183,p 0x6db64a4a0992731118a40c51852882942),(183,p 0x1b6d529282641cc4452902946),(122,p 0x1b6d529282641cc3c52902946),(365,p 0x36baa4a50447398314a),(244,p 0x36aaa4a50447398314a),(61,p 0xa92948739c294a)] ?_
  decide +kernel

theorem step45278 : Forces 14 118 12 [1,8,4,0,10,7,0,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step45279 : Forces 14 118 12 [1,8,4,11,10,7,0,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step45280 : Forces 14 118 12 [1,8,4,0,10,7,11,6,0,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step45281 : Forces 14 118 12 [1,8,4,0,10,7,0,6,11,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step159862 : Forces 14 118 15 [1,8,4,0,10,7,0,6,0,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step159863 : Forces 14 118 15 [1,8,4,14,10,7,0,6,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step159864 : Forces 14 118 15 [1,8,4,0,10,7,14,6,0,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8a94940949c68a41842082102),(1,p 0x1ab5932528122106)] ?_
  decide +kernel

theorem step173356 : Forces 14 118 16 [1,8,4,0,10,7,0,6,14,11,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step173357 : Forces 14 118 16 [1,8,4,15,10,7,0,6,14,11,0,2,3] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step180468 : Forces 14 118 17 [1,8,4,0,10,7,15,6,14,11,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180469 : Forces 14 118 17 [1,8,4,16,10,7,15,6,14,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step180470 : Forces 14 118 17 [1,8,4,0,10,7,15,6,14,11,16,2,3] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step173358 : Forces 14 118 16 [1,8,4,0,10,7,15,6,14,11,0,2,3] [] Required := by
  refine splitGap ?_ step180468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173359 : Forces 14 118 16 [1,8,4,0,10,7,0,6,14,11,15,2,3] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step159865 : Forces 14 118 15 [1,8,4,0,10,7,0,6,14,11,0,2,3] [] Required := by
  refine splitGap ?_ step173356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173357⟩, True.intro⟩, True.intro⟩, step173358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159866 : Forces 14 118 15 [1,8,4,0,10,7,0,6,0,11,14,2,3] [] Required := by
  refine priced 10 [(1,p 0x64a4a0990730839468c41852082902),(3,p 0x94a439ce)] ?_
  decide +kernel

theorem step131309 : Forces 14 118 14 [1,8,4,0,10,7,0,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step159862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159863⟩, True.intro⟩, True.intro⟩, step159864⟩, True.intro⟩, step159865⟩, True.intro⟩, step159866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83805 : Forces 14 118 13 [1,8,4,0,10,7,0,6,0,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step131309
  decide +kernel

theorem step45282 : Forces 14 118 12 [1,8,4,0,10,7,0,6,0,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step83805
  decide +kernel

theorem step45283 : Forces 14 118 12 [1,8,4,0,10,7,0,6,0,0,11,2,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step24461 : Forces 14 118 11 [1,8,4,0,10,7,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45279⟩, True.intro⟩, True.intro⟩, step45280⟩, True.intro⟩, step45281⟩, step45282⟩, step45283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24462 : Forces 14 118 11 [1,8,4,0,0,7,10,6,0,0,0,2,3] [] Required := by
  refine priced 10001 [(333,p 0x6db54a4a0524e25262268c41852082902),(667,p 0x36daa525025271e68841842082102),(667,p 0x6d55494a06922106),(333,p 0x6555494a06922106),(667,p 0x1955325281a2108)] ?_
  decide +kernel

theorem step24463 : Forces 14 118 11 [1,8,4,0,0,7,0,6,10,0,0,2,3] [] Required := by
  refine priced 9999 [(408,p 0x6db35491aa41528e62678e41862083102),(68,p 0x6db35491aa41524e62268c41862083102),(204,p 0x6db294914a41320e61a68a41842082102),(1021,p 0xdaa52924473986922106)] ?_
  decide +kernel

theorem step45284 : Forces 14 118 12 [1,8,4,0,0,7,0,6,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step45285 : Forces 14 118 12 [1,8,4,11,0,7,0,6,0,10,0,2,3] [] Required := by
  refine priced 10002 [(139,p 0x366ad46cd4a0a94731120a40c51862883142),(139,p 0x366ad454a4a0a92731118a40c51852882942),(1250,p 0xd9ab51529282641cc3462902946),(416,p 0x992940839c294a)] ?_
  decide +kernel

theorem step159867 : Forces 14 118 15 [1,8,4,0,11,7,0,6,0,10,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step159868 : Forces 14 118 15 [1,8,4,14,11,7,0,6,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step159869 : Forces 14 118 15 [1,8,4,0,11,7,14,6,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c58a41842082102)] ?_
  decide +kernel

theorem step173360 : Forces 14 118 16 [1,8,4,0,11,7,0,6,14,10,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step173361 : Forces 14 118 16 [1,8,4,15,11,7,0,6,14,10,0,2,3] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step180471 : Forces 14 118 17 [1,8,4,0,11,7,15,6,14,10,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180472 : Forces 14 118 17 [1,8,4,16,11,7,15,6,14,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step180473 : Forces 14 118 17 [1,8,4,0,11,7,15,6,14,10,16,2,3] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step173362 : Forces 14 118 16 [1,8,4,0,11,7,15,6,14,10,0,2,3] [] Required := by
  refine splitGap ?_ step180471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173363 : Forces 14 118 16 [1,8,4,0,11,7,0,6,14,10,15,2,3] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step159870 : Forces 14 118 15 [1,8,4,0,11,7,0,6,14,10,0,2,3] [] Required := by
  refine splitGap ?_ step173360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173361⟩, True.intro⟩, True.intro⟩, step173362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159871 : Forces 14 118 15 [1,8,4,0,11,7,0,6,0,10,14,2,3] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc2c420c2104)] ?_
  decide +kernel

theorem step131310 : Forces 14 118 14 [1,8,4,0,11,7,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step159867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159868⟩, True.intro⟩, True.intro⟩, step159869⟩, True.intro⟩, step159870⟩, True.intro⟩, step159871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83806 : Forces 14 118 13 [1,8,4,0,11,7,0,6,0,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step131310
  decide +kernel

theorem step45286 : Forces 14 118 12 [1,8,4,0,11,7,0,6,0,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step83806
  decide +kernel

theorem step45287 : Forces 14 118 12 [1,8,4,0,0,7,11,6,0,10,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e58a41842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step45288 : Forces 14 118 12 [1,8,4,0,0,7,0,6,11,10,0,2,3] [] Required := by
  refine priced 9998 [(571,p 0x366ad435691ab41528e62678c41862083102),(286,p 0xd9ab51320e61a58841842082102),(286,p 0x6ad64473986922106),(286,p 0x62d64473986922106)] ?_
  decide +kernel

theorem step45289 : Forces 14 118 12 [1,8,4,0,0,7,0,6,0,10,11,2,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step24464 : Forces 14 118 11 [1,8,4,0,0,7,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step45284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45285⟩, step45286⟩, True.intro⟩, step45287⟩, True.intro⟩, step45288⟩, True.intro⟩, step45289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24465 : Forces 14 118 11 [1,8,4,0,0,7,0,6,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step13055 : Forces 14 118 10 [1,8,4,0,0,7,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24460⟩, step24461⟩, True.intro⟩, step24462⟩, True.intro⟩, step24463⟩, step24464⟩, step24465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6198 : Forces 14 118 9 [1,8,4,0,0,7,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13055
  decide +kernel

theorem step6199 : Forces 14 118 9 [1,0,4,8,0,7,0,6,0,0,0,2,3] [] Required := by
  refine priced 10001 [(581,p 0xdb6d96941524e622394818a3162882),(466,p 0x6db54a4a0990730f18a4122082),(348,p 0x6d55494a088e730d14a4122082),(117,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step13056 : Forces 14 118 10 [1,0,4,0,8,7,0,6,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step45290 : Forces 14 118 12 [1,9,4,0,8,7,0,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step45291 : Forces 14 118 12 [1,9,4,11,8,7,0,6,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step45292 : Forces 14 118 12 [1,9,4,0,8,7,11,6,0,0,0,2,3] [] Required := by
  refine priced 10002 [(714,p 0x1b6d5292814938949868a41842082102),(715,p 0xdb6a94940949c58a41842082102),(357,p 0x6d54c94a02108),(357,p 0x5d54c94a02108)] ?_
  decide +kernel

theorem step45293 : Forces 14 118 12 [1,9,4,0,8,7,0,6,11,0,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x36d9aa48d520a94730939478c41862083102),(416,p 0x36d94a48a520990730739468a41842082102),(834,p 0x36a94a4911ce6122106)] ?_
  decide +kernel

theorem step83807 : Forces 14 118 13 [1,9,4,0,8,7,0,6,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83808 : Forces 14 118 13 [1,9,4,12,8,7,0,6,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83809 : Forces 14 118 13 [1,9,4,0,8,7,12,6,0,11,0,2,3] [] Required := by
  refine priced 10002 [(1333,p 0x6cd5a8a94940949c68a41842082102),(334,p 0xd9ab5152928122106),(2000,p 0x4a52)] ?_
  decide +kernel

theorem step83810 : Forces 14 118 13 [1,9,4,0,8,7,0,6,12,11,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83811 : Forces 14 118 13 [1,9,4,0,8,7,0,6,0,11,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step45294 : Forces 14 118 12 [1,9,4,0,8,7,0,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step83807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83808⟩, True.intro⟩, True.intro⟩, step83809⟩, True.intro⟩, step83810⟩, True.intro⟩, step83811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45295 : Forces 14 118 12 [1,9,4,0,8,7,0,6,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step24466 : Forces 14 118 11 [1,9,4,0,8,7,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45291⟩, True.intro⟩, True.intro⟩, step45292⟩, True.intro⟩, step45293⟩, step45294⟩, step45295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13057 : Forces 14 118 10 [1,9,4,0,8,7,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step24466
  decide +kernel

theorem step13058 : Forces 14 118 10 [1,0,4,9,8,7,0,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13059 : Forces 14 118 10 [1,0,4,0,8,7,9,6,0,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step13060 : Forces 14 118 10 [1,0,4,0,8,7,0,6,9,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step13061 : Forces 14 118 10 [1,0,4,0,8,7,0,6,0,9,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x6cd5a8d9a941528e612728f1c831a3082),(404,p 0x6cd5a8a94941320e610728d1483122082),(101,p 0x6cd5a8a94941120e60e728b10830e1882),(252,p 0x366ad45494a088e730910830e1882)] ?_
  decide +kernel

theorem step13062 : Forces 14 118 10 [1,0,4,0,8,7,0,6,0,0,9,2,3] [] Required := by
  refine priced 10000 [(143,p 0x36d9a941524e610728f1883162882),(214,p 0x36d96941524e610728f1883162882),(143,p 0x36d96941524e610728d1883162882),(357,p 0x36c94941320e610728d1883162882),(143,p 0x36a92941120e60e728b10830e1882),(643,p 0x55325282239cc10840e1882)] ?_
  decide +kernel

theorem step6200 : Forces 14 118 9 [1,0,4,0,8,7,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13057⟩, True.intro⟩, step13058⟩, True.intro⟩, True.intro⟩, step13059⟩, True.intro⟩, step13060⟩, step13061⟩, step13062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6201 : Forces 14 118 9 [1,0,4,0,0,7,8,6,0,0,0,2,3] [] Required := by
  refine priced 10001 [(263,p 0xdb6c94940a49c524c44d1883122082),(790,p 0xdb6a94940949c4a4c44d1483122082),(263,p 0x6db54a4a04a4e3cd1083122082),(263,p 0x36aaa4a5034910830e1882),(263,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step6202 : Forces 14 118 9 [1,0,4,0,0,7,0,6,8,0,0,2,3] [] Required := by
  refine priced 10000 [(259,p 0xdb66a9235482a51cc4d11c831a3082),(207,p 0xdb66a9235482a49cc44f18831a3082),(104,p 0xdb6629229482649cc3cd1883122082),(78,p 0xdb2529229482641cc34b1483122082),(1062,p 0x6d529492239cc34910830e1882)] ?_
  decide +kernel

theorem step6203 : Forces 14 118 9 [1,0,4,0,0,7,0,6,0,8,0,2,3] [] Required := by
  refine priced 10001 [(341,p 0xd9ab51b35282a51cc4cf18831a3082),(114,p 0xd9ab51529282641cc44b1483122082),(772,p 0xd9ab51529282641cc3cb1483122082),(23,p 0xd9ab51529282241cc3cb10830e1882),(91,p 0xd98b51529282241cc34910830e1882),(409,p 0x14a50a1082)] ?_
  decide +kernel

theorem step6204 : Forces 14 118 9 [1,0,4,0,0,7,0,6,0,0,8,2,3] [] Required := by
  refine priced 10000 [(313,p 0x6db2d282649cc44d1883162882),(244,p 0x6d929282649cc44d1883122082),(190,p 0x6d929282649cc3cd1883122082),(245,p 0x6d729282641cc3cd1883122082),(81,p 0x6d525282641cc34d1483122082),(136,p 0x6d525282241cc34910830e1882),(598,p 0x154c94a088e730d10840e1882)] ?_
  decide +kernel

theorem step2595 : Forces 14 118 8 [1,0,4,0,0,7,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6198⟩, True.intro⟩, step6199⟩, step6200⟩, True.intro⟩, step6201⟩, True.intro⟩, step6202⟩, step6203⟩, step6204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2596 : Forces 14 118 8 [1,0,4,0,0,0,7,6,0,0,0,2,3] [] Required := by
  refine priced 10002 [(146,p 0x1b6db2d2814939344f1883162882),(97,p 0x1b6d9292814939344d1483162882),(437,p 0x1b6d5292814939344d1483122082),(97,p 0x1b6d5292814939344b1483122082),(485,p 0x1b6d529281293913cb1483122082),(194,p 0x1b5d5252812938f34910830e1882),(292,p 0xdaa992940f2c910830e1882)] ?_
  decide +kernel

theorem step2597 : Forces 14 118 8 [1,0,4,0,0,0,0,6,7,0,0,2,3] [] Required := by
  refine priced 10000 [(477,p 0x1b6cd5246a905554cf18831a3082),(126,p 0x1b6cd52462905534cd1883162882),(201,p 0x1b5ca52452904d134b1483122082),(251,p 0xdaa52924cf34910830e1882),(327,p 0x36529444d2c910830e1882),(176,p 0xc94a51134b10840e1882)] ?_
  decide +kernel

theorem step2598 : Forces 14 118 8 [1,0,4,0,0,0,0,6,0,7,0,2,3] [] Required := by
  refine priced 10004 [(249,p 0x1b356a366a505554cf1c831a3082),(139,p 0x1b356a36625055344d1883162882),(795,p 0x1b356a2a52504d13cb1483122082),(119,p 0x1b356a2a52504513cb10830e1882),(149,p 0x4a523cd14a50e1882),(279,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step2599 : Forces 14 118 8 [1,0,4,0,0,0,0,6,0,0,7,2,3] [] Required := by
  refine priced 10000 [(642,p 0xdb65a5055344f1883162882),(67,p 0xdb652504d13cd1883122082),(68,p 0xdaa4a504d13cb1483122082),(101,p 0xdaa4a5044f34b10830e1882),(642,p 0xba64a5044f34910830e1882),(203,p 0xaa64a5044d34910830e1882),(135,p 0x4a523cd14a50a1082)] ?_
  decide +kernel

theorem step1376 : Forces 14 118 7 [1,0,4,0,0,0,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step2591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2592⟩, True.intro⟩, step2593⟩, step2594⟩, step2595⟩, step2596⟩, True.intro⟩, step2597⟩, step2598⟩, step2599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1377 : Forces 14 118 7 [1,0,4,0,0,0,0,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x36d9aa49555344d1883162882),(834,p 0x36a94a49344f34910830e1882)] ?_
  decide +kernel

end Pure14L118
