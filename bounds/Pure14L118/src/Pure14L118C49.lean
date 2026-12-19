import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12688 : Forces 14 118 10 [1,5,0,0,8,0,0,2,0,0,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step23782 : Forces 14 118 11 [1,5,9,0,8,0,0,2,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step23783 : Forces 14 118 11 [1,5,9,10,8,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step44471 : Forces 14 118 12 [1,5,9,0,8,10,0,2,0,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step44472 : Forces 14 118 12 [1,5,9,11,8,10,0,2,0,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step44473 : Forces 14 118 12 [1,5,9,0,8,10,11,2,0,0,0,4,3] [] Required := by
  refine priced 33 [(3,p 0x1b6d5292814938949868a41852082902),(5,p 0x6d54c94a02108),(1,p 0x154c94a02108)] ?_
  decide +kernel

theorem step44474 : Forces 14 118 12 [1,5,9,0,8,10,0,2,11,0,0,4,3] [] Required := by
  refine priced 10000 [(625,p 0x36d9aa48d520a92730939468c41862083102),(312,p 0xd94a50839c2108),(1563,p 0xb94a50839c2108)] ?_
  decide +kernel

theorem step83259 : Forces 14 118 13 [1,5,9,0,8,10,0,2,0,11,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83260 : Forces 14 118 13 [1,5,9,12,8,10,0,2,0,11,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83261 : Forces 14 118 13 [1,5,9,0,8,10,12,2,0,11,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step83262 : Forces 14 118 13 [1,5,9,0,8,10,0,2,12,11,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step83263 : Forces 14 118 13 [1,5,9,0,8,10,0,2,0,11,12,4,3] [] Required := by
  refine priced 10001 [(1667,p 0x2a525044839858841842082102),(1666,p 0x992940839c2108)] ?_
  decide +kernel

theorem step44475 : Forces 14 118 12 [1,5,9,0,8,10,0,2,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step83259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83260⟩, True.intro⟩, True.intro⟩, step83261⟩, True.intro⟩, step83262⟩, True.intro⟩, step83263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44476 : Forces 14 118 12 [1,5,9,0,8,10,0,2,0,0,11,4,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step23784 : Forces 14 118 11 [1,5,9,0,8,10,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step44471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44472⟩, True.intro⟩, True.intro⟩, step44473⟩, True.intro⟩, step44474⟩, step44475⟩, step44476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23785 : Forces 14 118 11 [1,5,9,0,8,0,10,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(435,p 0x6db54a4a0524e4c831468a41852082902),(869,p 0x6db54a4a04a4e44831458a41842082102),(870,p 0xcaa99294063182108),(435,p 0x5d54c94a0318c)] ?_
  decide +kernel

theorem step23786 : Forces 14 118 11 [1,5,9,0,8,0,0,2,10,0,0,4,3] [] Required := by
  refine priced 9998 [(143,p 0x6db35491aa41554931488c41862083102),(286,p 0x6db35491aa4154c931488c41862083102),(142,p 0x6db35491aa4154c931478c41852082902),(143,p 0x6db354916a4154c831478c41852082902),(857,p 0x3252944463182108)] ?_
  decide +kernel

theorem step44477 : Forces 14 118 12 [1,5,9,0,8,0,0,2,0,10,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step44478 : Forces 14 118 12 [1,5,9,11,8,0,0,2,0,10,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step83264 : Forces 14 118 13 [1,5,9,0,8,11,0,2,0,10,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83265 : Forces 14 118 13 [1,5,9,12,8,11,0,2,0,10,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83266 : Forces 14 118 13 [1,5,9,0,8,11,12,2,0,10,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step83267 : Forces 14 118 13 [1,5,9,0,8,11,0,2,12,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step83268 : Forces 14 118 13 [1,5,9,0,8,11,0,2,0,10,12,4,3] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step44479 : Forces 14 118 12 [1,5,9,0,8,11,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step83264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83265⟩, True.intro⟩, True.intro⟩, step83266⟩, True.intro⟩, step83267⟩, True.intro⟩, step83268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44480 : Forces 14 118 12 [1,5,9,0,8,0,11,2,0,10,0,4,3] [] Required := by
  refine priced 10002 [(476,p 0x366ad45cb4a0524e4c831468a41852082902),(953,p 0x366ad454a4a04a4e44831458a41842082102),(476,p 0x5ad64c94a0318c)] ?_
  decide +kernel

theorem step44481 : Forces 14 118 12 [1,5,9,0,8,0,0,2,11,10,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c931468c41852082902)] ?_
  decide +kernel

theorem step44482 : Forces 14 118 12 [1,5,9,0,8,0,0,2,0,10,11,4,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step23787 : Forces 14 118 11 [1,5,9,0,8,0,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step44477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44478⟩, True.intro⟩, step44479⟩, step44480⟩, True.intro⟩, step44481⟩, True.intro⟩, step44482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23788 : Forces 14 118 11 [1,5,9,0,8,0,0,2,0,0,10,4,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step12689 : Forces 14 118 10 [1,5,9,0,8,0,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23783⟩, True.intro⟩, step23784⟩, step23785⟩, True.intro⟩, step23786⟩, step23787⟩, step23788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12690 : Forces 14 118 10 [1,5,0,9,8,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 10001 [(215,p 0xdb6d9a94174c9314418834618830c2),(323,p 0xdb6d9894154c8314418834518828c2),(107,p 0xdb6c9694154c831441882c518828c2),(323,p 0xdb6a94941344831431882c518828c2),(107,p 0x1b553252822318c1c318818c2)] ?_
  decide +kernel

theorem step23789 : Forces 14 118 11 [1,5,0,0,8,9,0,2,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step44483 : Forces 14 118 12 [1,5,10,0,8,9,0,2,0,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step44484 : Forces 14 118 12 [1,5,10,11,8,9,0,2,0,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step44485 : Forces 14 118 12 [1,5,10,0,8,9,11,2,0,0,0,4,3] [] Required := by
  refine priced 33 [(3,p 0x1b6d5292814938949868a41852082902),(5,p 0x6d54c94a02108),(1,p 0x154c94a02108)] ?_
  decide +kernel

theorem step44486 : Forces 14 118 12 [1,5,10,0,8,9,0,2,11,0,0,4,3] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a92730939488c41862083102),(666,p 0x3652944473982108)] ?_
  decide +kernel

theorem step83269 : Forces 14 118 13 [1,5,10,0,8,9,0,2,0,11,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83270 : Forces 14 118 13 [1,5,10,12,8,9,0,2,0,11,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83271 : Forces 14 118 13 [1,5,10,0,8,9,12,2,0,11,0,4,3] [] Required := by
  refine priced 10000 [(263,p 0x1b356a366a50292714930949478c41862083102),(1053,p 0x6cd5a8a94940949c68841842082102),(263,p 0x62d65494a02108)] ?_
  decide +kernel

theorem step83272 : Forces 14 118 13 [1,5,10,0,8,9,0,2,12,11,0,4,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83273 : Forces 14 118 13 [1,5,10,0,8,9,0,2,0,11,12,4,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step44487 : Forces 14 118 12 [1,5,10,0,8,9,0,2,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step83269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83270⟩, True.intro⟩, True.intro⟩, step83271⟩, True.intro⟩, step83272⟩, True.intro⟩, step83273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44488 : Forces 14 118 12 [1,5,10,0,8,9,0,2,0,0,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23790 : Forces 14 118 11 [1,5,10,0,8,9,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step44483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44484⟩, True.intro⟩, True.intro⟩, step44485⟩, True.intro⟩, step44486⟩, step44487⟩, step44488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23791 : Forces 14 118 11 [1,5,0,10,8,9,0,2,0,0,0,4,3] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(527,p 0x36daa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step23792 : Forces 14 118 11 [1,5,0,0,8,9,10,2,0,0,0,4,3] [] Required := by
  refine priced 9996 [(370,p 0x6db6cc4a0524e292614929134618830c2),(741,p 0x1b6d5292812938d24418820c2),(370,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step23793 : Forces 14 118 11 [1,5,0,0,8,9,0,2,10,0,0,4,3] [] Required := by
  refine priced 10004 [(556,p 0x6db35491aa41524e612729134618830c2),(185,p 0x6db35491aa41524e612728d34518828c2),(370,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step44489 : Forces 14 118 12 [1,5,0,0,8,9,0,2,0,10,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step44490 : Forces 14 118 12 [1,5,11,0,8,9,0,2,0,10,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step44491 : Forces 14 118 12 [1,5,0,11,8,9,0,2,0,10,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44492 : Forces 14 118 12 [1,5,0,0,8,9,11,2,0,10,0,4,3] [] Required := by
  refine priced 10000 [(345,p 0x366ad46cc4a0524e292612929134618830c2),(1034,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step44493 : Forces 14 118 12 [1,5,0,0,8,9,0,2,11,10,0,4,3] [] Required := by
  refine priced 10000 [(345,p 0x366ad435691ab41728e614728f34618830c2),(172,p 0x366ad435691ab41524e612728f34518828c2),(173,p 0x366ad4356916b41524e610728f34518828c2),(172,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step44494 : Forces 14 118 12 [1,5,0,0,8,9,0,2,0,10,11,4,3] [] Required := by
  refine priced 9997 [(185,p 0xd9a941528e612729134618830c2),(185,p 0xd9a941524e610729134618830c2),(371,p 0xa94941320e610728d2c418820c2),(740,p 0x54a4a0890730b24318818c2)] ?_
  decide +kernel

theorem step23794 : Forces 14 118 11 [1,5,0,0,8,9,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step44489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44490⟩, step44491⟩, True.intro⟩, True.intro⟩, step44492⟩, True.intro⟩, step44493⟩, True.intro⟩, step44494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23795 : Forces 14 118 11 [1,5,0,0,8,9,0,2,0,0,10,4,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step12691 : Forces 14 118 10 [1,5,0,0,8,9,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23790⟩, step23791⟩, True.intro⟩, True.intro⟩, step23792⟩, True.intro⟩, step23793⟩, step23794⟩, step23795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23796 : Forces 14 118 11 [1,5,0,0,8,0,9,2,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step23797 : Forces 14 118 11 [1,5,10,0,8,0,9,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(435,p 0x6db54a4a0524e4c831468a41852082902),(869,p 0x6db54a4a04a4e44831458a41842082102),(870,p 0xcaa99294063182108),(435,p 0x5d54c94a0318c)] ?_
  decide +kernel

theorem step23798 : Forces 14 118 11 [1,5,0,10,8,0,9,2,0,0,0,4,3] [] Required := by
  refine priced 10002 [(69,p 0x6db6cd4a0524e4c831441882c518828c2),(764,p 0x6db64b4a0524e4c831441882c518828c2),(209,p 0x6db54a4a04a4e44831431882c518828c2),(208,p 0x6d54c94a0318c1c318818c2),(417,p 0x5ad6)] ?_
  decide +kernel

theorem step23799 : Forces 14 118 11 [1,5,0,0,8,10,9,2,0,0,0,4,3] [] Required := by
  refine priced 9996 [(370,p 0x6db6cc4a0524e292614929134618830c2),(741,p 0x1b6d5292812938d24418820c2),(370,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step23800 : Forces 14 118 11 [1,5,0,0,8,0,9,2,10,0,0,4,3] [] Required := by
  refine priced 10005 [(313,p 0x6db35491aa40d51ca94629344618830c2),(156,p 0x6db35491aa40d51ca92629134518828c2),(156,p 0x36b94a48a52088c628b24318818c2),(156,p 0x6ca52878c628b24318818c2),(938,p 0x19294a0c630b1c318818c2)] ?_
  decide +kernel

theorem step23801 : Forces 14 118 11 [1,5,0,0,8,0,9,2,0,10,0,4,3] [] Required := by
  refine priced 10001 [(118,p 0x6cd5a8d9a940b49ca92629134518828c2),(176,p 0x6cd5a8d9a940a49c99062912c518828c2),(471,p 0x6cd5a8a94940a49c890628d2c418820c2),(59,p 0x6cd5a8a94940a49c890628b2c418820c2),(470,p 0x6cd5a8a94940949c890628b2c418820c2),(59,p 0x6cd5a8a94940949c88c628b24318818c2)] ?_
  decide +kernel

theorem step83274 : Forces 14 118 13 [1,5,0,0,8,0,9,2,0,0,10,4,3] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step83275 : Forces 14 118 13 [1,5,12,0,8,0,9,2,0,0,10,4,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step83276 : Forces 14 118 13 [1,5,0,12,8,0,9,2,0,0,10,4,3] [] Required := by
  refine priced 9997 [(370,p 0x1b6cd4a05a4e4c9314418834518828c2),(741,p 0x1b54a4a04a4e44831431882c418820c2),(370,p 0x154c94a0318c1c318818c2)] ?_
  decide +kernel

theorem step83277 : Forces 14 118 13 [1,5,0,0,8,12,9,2,0,0,10,4,3] [] Required := by
  refine priced 10003 [(345,p 0x1b6cd4a05a4e252612929134618828c2),(345,p 0x6d7292812938d24418820c2),(1379,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step83278 : Forces 14 118 13 [1,5,0,0,8,0,9,2,12,0,10,4,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step83279 : Forces 14 118 13 [1,5,0,0,8,0,9,2,0,12,10,4,3] [] Required := by
  refine priced 10005 [(440,p 0xd9a940a49c99062912c518828c2),(769,p 0xa94940949c890628b2c418820c2),(220,p 0x4c94a088c628b1c318818c2),(109,p 0x63182108)] ?_
  decide +kernel

theorem step44495 : Forces 14 118 12 [1,5,0,0,8,0,9,2,0,0,10,4,3] [] Required := by
  refine splitGap ?_ step83274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83275⟩, step83276⟩, True.intro⟩, step83277⟩, True.intro⟩, True.intro⟩, step83278⟩, step83279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23802 : Forces 14 118 11 [1,5,0,0,8,0,9,2,0,0,10,4,3] [] Required := by
  refine advance 6 8 ?_ step44495
  decide +kernel

theorem step12692 : Forces 14 118 10 [1,5,0,0,8,0,9,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23797⟩, step23798⟩, True.intro⟩, step23799⟩, True.intro⟩, True.intro⟩, step23800⟩, step23801⟩, step23802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12693 : Forces 14 118 10 [1,5,0,0,8,0,0,2,9,0,0,4,3] [] Required := by
  refine priced 10003 [(450,p 0xdb66a9235482aa92629134618830c2),(181,p 0xdb66a9235482a990628d34518828c2),(270,p 0xdaa529229482688c628b24318818c2),(90,p 0x6ca52898c630b1c318818c2),(450,p 0x6ca52888c630b1c318818c2)] ?_
  decide +kernel

theorem step23803 : Forces 14 118 11 [1,5,0,0,8,0,0,2,0,9,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step44496 : Forces 14 118 12 [1,5,10,0,8,0,0,2,0,9,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step44497 : Forces 14 118 12 [1,5,10,11,8,0,0,2,0,9,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step83280 : Forces 14 118 13 [1,5,10,0,8,11,0,2,0,9,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83281 : Forces 14 118 13 [1,5,10,12,8,11,0,2,0,9,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83282 : Forces 14 118 13 [1,5,10,0,8,11,12,2,0,9,0,4,3] [] Required := by
  refine priced 10003 [(233,p 0x1b356a366a502d2714930949488c41862083102),(465,p 0x6cd5a8a94940a49c68a41842082102),(697,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step83283 : Forces 14 118 13 [1,5,10,0,8,11,0,2,12,9,0,4,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83284 : Forces 14 118 13 [1,5,10,0,8,11,0,2,0,9,12,4,3] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step44498 : Forces 14 118 12 [1,5,10,0,8,11,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step83280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83281⟩, True.intro⟩, True.intro⟩, step83282⟩, True.intro⟩, step83283⟩, True.intro⟩, step83284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44499 : Forces 14 118 12 [1,5,10,0,8,0,11,2,0,9,0,4,3] [] Required := by
  refine priced 10002 [(476,p 0x366ad45cb4a0524e4c831468a41852082902),(953,p 0x366ad454a4a04a4e44831458a41842082102),(476,p 0x5ad64c94a0318c)] ?_
  decide +kernel

theorem step44500 : Forces 14 118 12 [1,5,10,0,8,0,0,2,11,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c931468c41852082902)] ?_
  decide +kernel

theorem step44501 : Forces 14 118 12 [1,5,10,0,8,0,0,2,0,9,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23804 : Forces 14 118 11 [1,5,10,0,8,0,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step44496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44497⟩, True.intro⟩, step44498⟩, step44499⟩, True.intro⟩, step44500⟩, True.intro⟩, step44501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23805 : Forces 14 118 11 [1,5,0,10,8,0,0,2,0,9,0,4,3] [] Required := by
  refine priced 49 [(1,p 0x6cd5a8d9a9417549314418834618830c2),(1,p 0x6cd5a8d9a94154c831441882c518828c2),(4,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step44502 : Forces 14 118 12 [1,5,0,0,8,10,0,2,0,9,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step83285 : Forces 14 118 13 [1,5,11,0,8,10,0,2,0,9,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83286 : Forces 14 118 13 [1,5,11,12,8,10,0,2,0,9,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83287 : Forces 14 118 13 [1,5,11,0,8,10,12,2,0,9,0,4,3] [] Required := by
  refine priced 10003 [(233,p 0x1b356a366a502d2714930949488c41862083102),(465,p 0x6cd5a8a94940a49c68a41842082102),(697,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step83288 : Forces 14 118 13 [1,5,11,0,8,10,0,2,12,9,0,4,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83289 : Forces 14 118 13 [1,5,11,0,8,10,0,2,0,9,12,4,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step44503 : Forces 14 118 12 [1,5,11,0,8,10,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step83285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83286⟩, True.intro⟩, True.intro⟩, step83287⟩, True.intro⟩, step83288⟩, True.intro⟩, step83289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44504 : Forces 14 118 12 [1,5,0,11,8,10,0,2,0,9,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44505 : Forces 14 118 12 [1,5,0,0,8,10,11,2,0,9,0,4,3] [] Required := by
  refine priced 10000 [(294,p 0x366ad46cd4a0524e292614929134618830c2),(882,p 0xd9ab515292812938d24418820c2),(295,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step44506 : Forces 14 118 12 [1,5,0,0,8,10,0,2,11,9,0,4,3] [] Required := by
  refine priced 10000 [(345,p 0x366ad435691ab41728e614728f34618830c2),(172,p 0x366ad435691ab41524e612728f34518828c2),(173,p 0x366ad4356916b41524e610728f34518828c2),(172,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step44507 : Forces 14 118 12 [1,5,0,0,8,10,0,2,0,9,11,4,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step23806 : Forces 14 118 11 [1,5,0,0,8,10,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step44502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44503⟩, step44504⟩, True.intro⟩, True.intro⟩, step44505⟩, True.intro⟩, step44506⟩, True.intro⟩, step44507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23807 : Forces 14 118 11 [1,5,0,0,8,0,10,2,0,9,0,4,3] [] Required := by
  refine priced 10001 [(118,p 0x6cd5a8d9a940b49ca92629134518828c2),(176,p 0x6cd5a8d9a940a49c99062912c518828c2),(471,p 0x6cd5a8a94940a49c890628d2c418820c2),(59,p 0x6cd5a8a94940a49c890628b2c418820c2),(470,p 0x6cd5a8a94940949c890628b2c418820c2),(59,p 0x6cd5a8a94940949c88c628b24318818c2)] ?_
  decide +kernel

theorem step23808 : Forces 14 118 11 [1,5,0,0,8,0,0,2,10,9,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step23809 : Forces 14 118 11 [1,5,0,0,8,0,0,2,0,9,10,4,3] [] Required := by
  refine priced 10004 [(286,p 0x1b35282a990628f34518828c2),(857,p 0x17292826890628d2c418820c2),(286,p 0x1529282288c628b24318818c2)] ?_
  decide +kernel

theorem step12694 : Forces 14 118 10 [1,5,0,0,8,0,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step23803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23804⟩, step23805⟩, True.intro⟩, step23806⟩, step23807⟩, True.intro⟩, step23808⟩, True.intro⟩, step23809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23810 : Forces 14 118 11 [1,5,0,0,8,0,0,2,0,0,9,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step23811 : Forces 14 118 11 [1,5,10,0,8,0,0,2,0,0,9,4,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step23812 : Forces 14 118 11 [1,5,0,10,8,0,0,2,0,0,9,4,3] [] Required := by
  refine priced 20 [(1,p 0x36d9a94154c8314418834518828c2),(1,p 0x36a94941344831431882c418820c2),(1,p 0x154c94a089a318a1c318818c2)] ?_
  decide +kernel

theorem step44508 : Forces 14 118 12 [1,5,0,0,8,10,0,2,0,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step44509 : Forces 14 118 12 [1,5,11,0,8,10,0,2,0,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44510 : Forces 14 118 12 [1,5,0,11,8,10,0,2,0,0,9,4,3] [] Required := by
  refine priced 10001 [(526,p 0x1b6cd4a0a92730939441c834618830c2),(527,p 0xdaa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step44511 : Forces 14 118 12 [1,5,0,0,8,10,11,2,0,0,9,4,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step44512 : Forces 14 118 12 [1,5,0,0,8,10,0,2,11,0,9,4,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step44513 : Forces 14 118 12 [1,5,0,0,8,10,0,2,0,11,9,4,3] [] Required := by
  refine priced 4 [(1,p 0x54a4a0890730d24318818c2)] ?_
  decide +kernel

theorem step23813 : Forces 14 118 11 [1,5,0,0,8,10,0,2,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step44508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44509⟩, step44510⟩, True.intro⟩, True.intro⟩, step44511⟩, True.intro⟩, step44512⟩, step44513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44514 : Forces 14 118 12 [1,5,0,0,8,0,10,2,0,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step44515 : Forces 14 118 12 [1,5,11,0,8,0,10,2,0,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44516 : Forces 14 118 12 [1,5,0,11,8,0,10,2,0,0,9,4,3] [] Required := by
  refine priced 10003 [(286,p 0x1b6cd4a05a4e4c8314418834518828c2),(857,p 0x1b54a4a04a4e44831431882c418820c2),(143,p 0x154c94a0318c1c318818c2),(714,p 0x2a992940631818c6)] ?_
  decide +kernel

theorem step44517 : Forces 14 118 12 [1,5,0,0,8,11,10,2,0,0,9,4,3] [] Required := by
  refine priced 9999 [(370,p 0x1b6cc4a0524e25261292912c518828c2),(371,p 0x6d7292812938d24418820c2),(1481,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step44518 : Forces 14 118 12 [1,5,0,0,8,0,10,2,11,0,9,4,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step44519 : Forces 14 118 12 [1,5,0,0,8,0,10,2,0,11,9,4,3] [] Required := by
  refine priced 5002 [(278,p 0xd98940a49c990628f2c518828c2),(833,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step23814 : Forces 14 118 11 [1,5,0,0,8,0,10,2,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step44514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44515⟩, step44516⟩, True.intro⟩, step44517⟩, True.intro⟩, True.intro⟩, step44518⟩, step44519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23815 : Forces 14 118 11 [1,5,0,0,8,0,0,2,10,0,9,4,3] [] Required := by
  refine priced 10002 [(422,p 0x366a9235482e992629134618830c2),(84,p 0x366a9235482e99262912c518828c2),(127,p 0x366a9235482e990628d2c518828c2),(126,p 0x2d4a2278c628b1c318818c2),(887,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step23816 : Forces 14 118 11 [1,5,0,0,8,0,0,2,0,10,9,4,3] [] Required := by
  refine priced 10004 [(286,p 0x1b35282a990628f34518828c2),(857,p 0x17292826890628d2c418820c2),(286,p 0x1529282288c628b24318818c2)] ?_
  decide +kernel

theorem step12695 : Forces 14 118 10 [1,5,0,0,8,0,0,2,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step23810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23811⟩, step23812⟩, True.intro⟩, step23813⟩, step23814⟩, True.intro⟩, step23815⟩, step23816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6014 : Forces 14 118 9 [1,5,0,0,8,0,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step12688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12689⟩, step12690⟩, True.intro⟩, step12691⟩, step12692⟩, True.intro⟩, step12693⟩, step12694⟩, step12695⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
