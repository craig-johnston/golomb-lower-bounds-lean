import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13538 : Forces 14 118 10 [1,7,6,0,0,0,0,4,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a278c41852082902),(2,p 0x1b6d529282689e68841842082102),(2,p 0x1b55325282279a2108)] ?_
  decide +kernel

theorem step13539 : Forces 14 118 10 [1,7,6,9,0,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(175,p 0xdb6a9494154d11ca40c51852882942),(1053,p 0x36daa52504d13462902946),(176,p 0x36aaa52504d13452902946),(526,p 0x1b55529282279a2948),(175,p 0x1b55525282279a2948)] ?_
  decide +kernel

theorem step25981 : Forces 14 118 11 [1,7,6,0,9,0,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step25982 : Forces 14 118 11 [1,7,6,10,9,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step48074 : Forces 14 118 12 [1,7,6,0,9,10,0,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step48075 : Forces 14 118 12 [1,7,6,11,9,10,0,4,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step48076 : Forces 14 118 12 [1,7,6,0,9,10,11,4,0,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b6d5292814938949868a41842082102),(1,p 0xdb6a94940949c68a41842082102),(2,p 0x6554c94a02108)] ?_
  decide +kernel

theorem step48077 : Forces 14 118 12 [1,7,6,0,9,10,0,4,11,0,0,2,3] [] Required := by
  refine priced 10004 [(333,p 0x36d9aa48d520a94730939488c41862083102),(334,p 0x36d9aa48d520a92730939478c41862083102),(1000,p 0xc94a50839c2108)] ?_
  decide +kernel

theorem step86322 : Forces 14 118 13 [1,7,6,0,9,10,0,4,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86323 : Forces 14 118 13 [1,7,6,12,9,10,0,4,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step86324 : Forces 14 118 13 [1,7,6,0,9,10,12,4,0,11,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c58a41842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step173671 : Forces 14 118 16 [1,7,6,0,9,10,0,4,12,11,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step173672 : Forces 14 118 16 [1,7,6,15,9,10,0,4,12,11,0,2,3] [] Required := by
  refine priced 28 [(2,p 0x1b356a1ab48d5a0a94730939439c8),(1,p 0x1b2d6a2241cc)] ?_
  decide +kernel

theorem step173673 : Forces 14 118 16 [1,7,6,0,9,10,15,4,12,11,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step173674 : Forces 14 118 16 [1,7,6,0,9,10,0,4,12,11,15,2,3] [] Required := by
  refine priced 9998 [(769,p 0xa92730939478c41862083102),(1539,p 0x39ce)] ?_
  decide +kernel

theorem step160555 : Forces 14 118 15 [1,7,6,0,9,10,0,4,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step173671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173672⟩, True.intro⟩, True.intro⟩, step173673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132705 : Forces 14 118 14 [1,7,6,0,9,10,0,4,12,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160555
  decide +kernel

theorem step86325 : Forces 14 118 13 [1,7,6,0,9,10,0,4,12,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step132705
  decide +kernel

theorem step86326 : Forces 14 118 13 [1,7,6,0,9,10,0,4,0,11,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step48078 : Forces 14 118 12 [1,7,6,0,9,10,0,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step86322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86323⟩, True.intro⟩, True.intro⟩, step86324⟩, True.intro⟩, step86325⟩, True.intro⟩, step86326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48079 : Forces 14 118 12 [1,7,6,0,9,10,0,4,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25983 : Forces 14 118 11 [1,7,6,0,9,10,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step48074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48075⟩, True.intro⟩, True.intro⟩, step48076⟩, True.intro⟩, step48077⟩, step48078⟩, step48079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25984 : Forces 14 118 11 [1,7,6,0,9,0,10,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step25985 : Forces 14 118 11 [1,7,6,0,9,0,0,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step48080 : Forces 14 118 12 [1,7,6,0,9,0,0,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step48081 : Forces 14 118 12 [1,7,6,11,9,0,0,4,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step86327 : Forces 14 118 13 [1,7,6,0,9,11,0,4,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86328 : Forces 14 118 13 [1,7,6,12,9,11,0,4,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step86329 : Forces 14 118 13 [1,7,6,0,9,11,12,4,0,10,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c58a41842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step86330 : Forces 14 118 13 [1,7,6,0,9,11,0,4,12,10,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0x1b356a1ab48d5a0a94730939478c41862083102),(435,p 0x1b356a1ab48c5a0a92730839468c41852082902),(869,p 0x39ce)] ?_
  decide +kernel

theorem step86331 : Forces 14 118 13 [1,7,6,0,9,11,0,4,0,10,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step48082 : Forces 14 118 12 [1,7,6,0,9,11,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step86327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86328⟩, True.intro⟩, True.intro⟩, step86329⟩, True.intro⟩, step86330⟩, True.intro⟩, step86331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48083 : Forces 14 118 12 [1,7,6,0,9,0,11,4,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step48084 : Forces 14 118 12 [1,7,6,0,9,0,0,4,11,10,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x366ad4356918b4154c831468c41852082902),(455,p 0x4463182108),(454,p 0x3c63182108),(455,p 0x1e318c)] ?_
  decide +kernel

theorem step48085 : Forces 14 118 12 [1,7,6,0,9,0,0,4,0,10,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25986 : Forces 14 118 11 [1,7,6,0,9,0,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step48080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48081⟩, True.intro⟩, step48082⟩, step48083⟩, True.intro⟩, step48084⟩, True.intro⟩, step48085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25987 : Forces 14 118 11 [1,7,6,0,9,0,0,4,0,0,10,2,3] [] Required := by
  refine priced 2 [(1,p 0x2e99294113463142908)] ?_
  decide +kernel

theorem step13540 : Forces 14 118 10 [1,7,6,0,9,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25982⟩, True.intro⟩, step25983⟩, step25984⟩, True.intro⟩, step25985⟩, step25986⟩, step25987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25988 : Forces 14 118 11 [1,7,6,0,0,9,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step25989 : Forces 14 118 11 [1,7,6,10,0,9,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step48086 : Forces 14 118 12 [1,7,6,0,10,9,0,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step48087 : Forces 14 118 12 [1,7,6,11,10,9,0,4,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step48088 : Forces 14 118 12 [1,7,6,0,10,9,11,4,0,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b6d5292814938949868a41842082102),(1,p 0xdb6a94940949c68a41842082102),(2,p 0x6554c94a02108)] ?_
  decide +kernel

theorem step86332 : Forces 14 118 13 [1,7,6,0,10,9,0,4,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step86333 : Forces 14 118 13 [1,7,6,12,10,9,0,4,11,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step86334 : Forces 14 118 13 [1,7,6,0,10,9,12,4,11,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52922948162106)] ?_
  decide +kernel

theorem step86335 : Forces 14 118 13 [1,7,6,0,10,9,0,4,11,12,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0x1b356a1ab48d5a0a94730939478c41862083102),(435,p 0x1b356a1ab48c5a0a92730839468c41852082902),(869,p 0x39ce)] ?_
  decide +kernel

theorem step86336 : Forces 14 118 13 [1,7,6,0,10,9,0,4,11,0,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step48089 : Forces 14 118 12 [1,7,6,0,10,9,0,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step86332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86333⟩, True.intro⟩, True.intro⟩, step86334⟩, True.intro⟩, True.intro⟩, step86335⟩, step86336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86337 : Forces 14 118 13 [1,7,6,0,10,9,0,4,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86338 : Forces 14 118 13 [1,7,6,12,10,9,0,4,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step86339 : Forces 14 118 13 [1,7,6,0,10,9,12,4,0,11,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c58a41842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step173675 : Forces 14 118 16 [1,7,6,0,10,9,0,4,12,11,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step173676 : Forces 14 118 16 [1,7,6,15,10,9,0,4,12,11,0,2,3] [] Required := by
  refine priced 28 [(2,p 0x1b356a1ab48d5a0a94730939439c8),(1,p 0x1b2d6a2241cc)] ?_
  decide +kernel

theorem step173677 : Forces 14 118 16 [1,7,6,0,10,9,15,4,12,11,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step173678 : Forces 14 118 16 [1,7,6,0,10,9,0,4,12,11,15,2,3] [] Required := by
  refine priced 9999 [(769,p 0x990730839468c41852082902),(2308,p 0x839c2108)] ?_
  decide +kernel

theorem step160556 : Forces 14 118 15 [1,7,6,0,10,9,0,4,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step173675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173676⟩, True.intro⟩, True.intro⟩, step173677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132706 : Forces 14 118 14 [1,7,6,0,10,9,0,4,12,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160556
  decide +kernel

theorem step86340 : Forces 14 118 13 [1,7,6,0,10,9,0,4,12,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step132706
  decide +kernel

theorem step86341 : Forces 14 118 13 [1,7,6,0,10,9,0,4,0,11,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step48090 : Forces 14 118 12 [1,7,6,0,10,9,0,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step86337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86338⟩, True.intro⟩, True.intro⟩, step86339⟩, True.intro⟩, step86340⟩, True.intro⟩, step86341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48091 : Forces 14 118 12 [1,7,6,0,10,9,0,4,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25990 : Forces 14 118 11 [1,7,6,0,10,9,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step48086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48087⟩, True.intro⟩, True.intro⟩, step48088⟩, True.intro⟩, step48089⟩, step48090⟩, step48091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25991 : Forces 14 118 11 [1,7,6,0,0,9,10,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step25992 : Forces 14 118 11 [1,7,6,0,0,9,0,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step48092 : Forces 14 118 12 [1,7,6,0,0,9,0,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step48093 : Forces 14 118 12 [1,7,6,11,0,9,0,4,0,10,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x366ad454a4a0a92731118a40c51852882942),(1389,p 0xd9ab51529282641cc3462902946),(277,p 0x992940839c294a)] ?_
  decide +kernel

theorem step86342 : Forces 14 118 13 [1,7,6,0,11,9,0,4,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86343 : Forces 14 118 13 [1,7,6,12,11,9,0,4,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step86344 : Forces 14 118 13 [1,7,6,0,11,9,12,4,0,10,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c58a41842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step173679 : Forces 14 118 16 [1,7,6,0,11,9,0,4,12,10,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step173680 : Forces 14 118 16 [1,7,6,15,11,9,0,4,12,10,0,2,3] [] Required := by
  refine collision 3 5 7 10 26 ?_
  decide +kernel

theorem step184899 : Forces 14 118 18 [1,7,6,0,11,9,15,4,12,10,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184900 : Forces 14 118 18 [1,7,6,17,11,9,15,4,12,10,0,2,3] [] Required := by
  refine collision 1 5 6 10 41 ?_
  decide +kernel

theorem step184901 : Forces 14 118 18 [1,7,6,0,11,9,15,4,12,10,17,2,3] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step180692 : Forces 14 118 17 [1,7,6,0,11,9,15,4,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step184899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173681 : Forces 14 118 16 [1,7,6,0,11,9,15,4,12,10,0,2,3] [] Required := by
  refine advance 7 9 ?_ step180692
  decide +kernel

theorem step173682 : Forces 14 118 16 [1,7,6,0,11,9,0,4,12,10,15,2,3] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step160557 : Forces 14 118 15 [1,7,6,0,11,9,0,4,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step173679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173680⟩, True.intro⟩, True.intro⟩, step173681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132707 : Forces 14 118 14 [1,7,6,0,11,9,0,4,12,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160557
  decide +kernel

theorem step86345 : Forces 14 118 13 [1,7,6,0,11,9,0,4,12,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step132707
  decide +kernel

theorem step86346 : Forces 14 118 13 [1,7,6,0,11,9,0,4,0,10,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step48094 : Forces 14 118 12 [1,7,6,0,11,9,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step86342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86343⟩, True.intro⟩, True.intro⟩, step86344⟩, True.intro⟩, step86345⟩, True.intro⟩, step86346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48095 : Forces 14 118 12 [1,7,6,0,0,9,11,4,0,10,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e25262268a41842082102),(834,p 0x1b356a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step48096 : Forces 14 118 12 [1,7,6,0,0,9,0,4,11,10,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad435691ab41528e62678c41862083102),(132,p 0x366ad435691ab41528e62268c41852082902),(263,p 0xd98b51320e61a58841842082102),(263,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step48097 : Forces 14 118 12 [1,7,6,0,0,9,0,4,0,10,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25993 : Forces 14 118 11 [1,7,6,0,0,9,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step48092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48093⟩, step48094⟩, True.intro⟩, step48095⟩, True.intro⟩, step48096⟩, True.intro⟩, step48097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25994 : Forces 14 118 11 [1,7,6,0,0,9,0,4,0,0,10,2,3] [] Required := by
  refine priced 10001 [(1154,p 0x36a94941120e61a68841842082102),(1538,p 0x2a99294111ce61a2108),(770,p 0xaa64a501ce71a2108),(769,p 0x152529162108)] ?_
  decide +kernel

theorem step13541 : Forces 14 118 10 [1,7,6,0,0,9,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25989⟩, step25990⟩, True.intro⟩, step25991⟩, True.intro⟩, step25992⟩, step25993⟩, step25994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13542 : Forces 14 118 10 [1,7,6,0,0,0,9,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step13543 : Forces 14 118 10 [1,7,6,0,0,0,0,4,9,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step25995 : Forces 14 118 11 [1,7,6,0,0,0,0,4,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step25996 : Forces 14 118 11 [1,7,6,10,0,0,0,4,0,9,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a8a94941544f18a40a51852882942),(454,p 0x6cd5a8a94941344d14a40a51852882942),(909,p 0x1b316a2a52504d13452902946)] ?_
  decide +kernel

theorem step48098 : Forces 14 118 12 [1,7,6,0,10,0,0,4,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step48099 : Forces 14 118 12 [1,7,6,11,10,0,0,4,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step86347 : Forces 14 118 13 [1,7,6,0,10,11,0,4,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86348 : Forces 14 118 13 [1,7,6,12,10,11,0,4,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step86349 : Forces 14 118 13 [1,7,6,0,10,11,12,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c58a41842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step86350 : Forces 14 118 13 [1,7,6,0,10,11,0,4,12,9,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step86351 : Forces 14 118 13 [1,7,6,0,10,11,0,4,0,9,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step48100 : Forces 14 118 12 [1,7,6,0,10,11,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step86347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86348⟩, True.intro⟩, True.intro⟩, step86349⟩, True.intro⟩, step86350⟩, True.intro⟩, step86351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48101 : Forces 14 118 12 [1,7,6,0,10,0,11,4,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step48102 : Forces 14 118 12 [1,7,6,0,10,0,0,4,11,9,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x366ad4356918b4154c831468c41852082902),(455,p 0x4463182108),(454,p 0x3c63182108),(455,p 0x1e318c)] ?_
  decide +kernel

theorem step48103 : Forces 14 118 12 [1,7,6,0,10,0,0,4,0,9,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25997 : Forces 14 118 11 [1,7,6,0,10,0,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step48098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48099⟩, True.intro⟩, step48100⟩, step48101⟩, True.intro⟩, step48102⟩, True.intro⟩, step48103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48104 : Forces 14 118 12 [1,7,6,0,0,10,0,4,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step48105 : Forces 14 118 12 [1,7,6,11,0,10,0,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x366ad454a4a0a92731118a40c51852882942),(1389,p 0xd9ab51529282641cc3462902946),(277,p 0x992940839c294a)] ?_
  decide +kernel

theorem step86352 : Forces 14 118 13 [1,7,6,0,11,10,0,4,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86353 : Forces 14 118 13 [1,7,6,12,11,10,0,4,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step86354 : Forces 14 118 13 [1,7,6,0,11,10,12,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c58a41842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step86355 : Forces 14 118 13 [1,7,6,0,11,10,0,4,12,9,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step86356 : Forces 14 118 13 [1,7,6,0,11,10,0,4,0,9,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step48106 : Forces 14 118 12 [1,7,6,0,11,10,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step86352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86353⟩, True.intro⟩, True.intro⟩, step86354⟩, True.intro⟩, step86355⟩, True.intro⟩, step86356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48107 : Forces 14 118 12 [1,7,6,0,0,10,11,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e25262268a41842082102),(834,p 0x1b356a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step48108 : Forces 14 118 12 [1,7,6,0,0,10,0,4,11,9,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad435691ab41528e62678c41862083102),(132,p 0x366ad435691ab41528e62268c41852082902),(263,p 0xd98b51320e61a58841842082102),(263,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step48109 : Forces 14 118 12 [1,7,6,0,0,10,0,4,0,9,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25998 : Forces 14 118 11 [1,7,6,0,0,10,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step48104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48105⟩, step48106⟩, True.intro⟩, step48107⟩, True.intro⟩, step48108⟩, True.intro⟩, step48109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25999 : Forces 14 118 11 [1,7,6,0,0,0,10,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step26000 : Forces 14 118 11 [1,7,6,0,0,0,0,4,10,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step26001 : Forces 14 118 11 [1,7,6,0,0,0,0,4,0,9,10,2,3] [] Required := by
  refine priced 10002 [(30,p 0x1b35282aaa678e41862083102),(31,p 0x1b2d282aaa678e41862083102),(427,p 0x1b29282a9a268c41852082902),(183,p 0x192928269a268c41852082902),(183,p 0x152928268a258a41842082102),(122,p 0x1529282689e58a41842082102),(609,p 0x5494a089e6922106),(61,p 0x94a479a294a)] ?_
  decide +kernel

theorem step13544 : Forces 14 118 10 [1,7,6,0,0,0,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25996⟩, step25997⟩, step25998⟩, step25999⟩, True.intro⟩, step26000⟩, True.intro⟩, step26001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13545 : Forces 14 118 10 [1,7,6,0,0,0,0,4,0,0,9,2,3] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step6408 : Forces 14 118 9 [1,7,6,0,0,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13539⟩, step13540⟩, step13541⟩, step13542⟩, True.intro⟩, step13543⟩, step13544⟩, step13545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2813 : Forces 14 118 8 [1,7,6,0,0,0,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6408
  decide +kernel

theorem step2814 : Forces 14 118 8 [1,0,6,7,0,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(481,p 0x1b6db2d282a9a2394818a3162882),(288,p 0x1b6d529282689e314814a3122082),(385,p 0xdb6a94941344f18a4122082),(288,p 0xdaaa9294113cd14a4122082),(96,p 0x36aa64a5044f18a50e1882)] ?_
  decide +kernel

theorem step6409 : Forces 14 118 9 [1,0,6,0,7,0,0,4,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step26002 : Forces 14 118 11 [1,8,6,0,7,0,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step26003 : Forces 14 118 11 [1,8,6,10,7,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step48110 : Forces 14 118 12 [1,8,6,0,7,10,0,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step48111 : Forces 14 118 12 [1,8,6,11,7,10,0,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step48112 : Forces 14 118 12 [1,8,6,0,7,10,11,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step48113 : Forces 14 118 12 [1,8,6,0,7,10,0,4,11,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step86357 : Forces 14 118 13 [1,8,6,0,7,10,0,4,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86358 : Forces 14 118 13 [1,8,6,12,7,10,0,4,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step86359 : Forces 14 118 13 [1,8,6,0,7,10,12,4,0,11,0,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x6cd5a8a94940949c68a41842082102),(1428,p 0x2d6b264a50)] ?_
  decide +kernel

theorem step86360 : Forces 14 118 13 [1,8,6,0,7,10,0,4,12,11,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0x1b356a1ab48d5a0a94730939478c41862083102),(435,p 0x1b356a1ab48c5a0a92730839468c41852082902),(869,p 0x39ce)] ?_
  decide +kernel

theorem step86361 : Forces 14 118 13 [1,8,6,0,7,10,0,4,0,11,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step48114 : Forces 14 118 12 [1,8,6,0,7,10,0,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step86357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86358⟩, True.intro⟩, True.intro⟩, step86359⟩, True.intro⟩, step86360⟩, True.intro⟩, step86361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48115 : Forces 14 118 12 [1,8,6,0,7,10,0,4,0,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0xdaa525044839858a41842082102),(1,p 0xaa64a504473982108),(1,p 0x2a992940739c2108)] ?_
  decide +kernel

theorem step26004 : Forces 14 118 11 [1,8,6,0,7,10,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step48110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48111⟩, True.intro⟩, True.intro⟩, step48112⟩, True.intro⟩, step48113⟩, step48114⟩, step48115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26005 : Forces 14 118 11 [1,8,6,0,7,0,10,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step26006 : Forces 14 118 11 [1,8,6,0,7,0,0,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step48116 : Forces 14 118 12 [1,8,6,0,7,0,0,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step48117 : Forces 14 118 12 [1,8,6,11,7,0,0,4,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step86362 : Forces 14 118 13 [1,8,6,0,7,11,0,4,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86363 : Forces 14 118 13 [1,8,6,12,7,11,0,4,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step86364 : Forces 14 118 13 [1,8,6,0,7,11,12,4,0,10,0,2,3] [] Required := by
  refine priced 10004 [(132,p 0x1b356a366a50292714930949488c41862083102),(263,p 0x1b356a366250292712930949468c41852082902),(921,p 0x6cd5a8a94940949c58a41842082102)] ?_
  decide +kernel

theorem step86365 : Forces 14 118 13 [1,8,6,0,7,11,0,4,12,10,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0x1b356a1ab48d5a0a94730939478c41862083102),(435,p 0x1b356a1ab48c5a0a92730839468c41852082902),(869,p 0x39ce)] ?_
  decide +kernel

theorem step86366 : Forces 14 118 13 [1,8,6,0,7,11,0,4,0,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48118 : Forces 14 118 12 [1,8,6,0,7,11,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step86362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86363⟩, True.intro⟩, True.intro⟩, step86364⟩, True.intro⟩, step86365⟩, True.intro⟩, step86366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48119 : Forces 14 118 12 [1,8,6,0,7,0,11,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step48120 : Forces 14 118 12 [1,8,6,0,7,0,0,4,11,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step48121 : Forces 14 118 12 [1,8,6,0,7,0,0,4,0,10,11,2,3] [] Required := by
  refine priced 10002 [(1429,p 0xa9494133c631458a41842082102),(1428,p 0x99294113c63142108)] ?_
  decide +kernel

theorem step26007 : Forces 14 118 11 [1,8,6,0,7,0,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step48116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48117⟩, True.intro⟩, step48118⟩, step48119⟩, True.intro⟩, step48120⟩, True.intro⟩, step48121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26008 : Forces 14 118 11 [1,8,6,0,7,0,0,4,0,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13546 : Forces 14 118 10 [1,8,6,0,7,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step26002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26003⟩, True.intro⟩, step26004⟩, step26005⟩, True.intro⟩, step26006⟩, step26007⟩, step26008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6410 : Forces 14 118 9 [1,8,6,0,7,0,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13546
  decide +kernel

theorem step6411 : Forces 14 118 9 [1,0,6,8,7,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6412 : Forces 14 118 9 [1,0,6,0,7,8,0,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(23,p 0xdb6d9a941528e61272911c831a3082),(452,p 0xdb6d9a941524e612728f18831a3082),(458,p 0xdb6a94941320e610728d1483122082),(53,p 0xdb6a94941120e60e728b10830e1882),(411,p 0x1b55325282239cc10840e1882),(322,p 0x294a0a1082)] ?_
  decide +kernel

theorem step6413 : Forces 14 118 9 [1,0,6,0,7,0,8,4,0,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0xdb6d94940a49c990628d1483162882),(833,p 0xdb6a94940949c890628b1483122082),(208,p 0xdaaa92940949c88e628b10830e1882),(209,p 0xdaaa92940949c78c628b10830e1882)] ?_
  decide +kernel

theorem step6414 : Forces 14 118 9 [1,0,6,0,7,0,0,4,8,0,0,2,3] [] Required := by
  refine priced 10002 [(152,p 0xdb66a9235482a992628d1883162882),(757,p 0xdb66a9229482a992628d1883162882),(227,p 0x1b294a2268c628b10830e1882),(228,p 0x6ca52889a318a10840e1882)] ?_
  decide +kernel

theorem step6415 : Forces 14 118 9 [1,0,6,0,7,0,0,4,0,8,0,2,3] [] Required := by
  refine priced 10001 [(625,p 0xd9ab51b2d282a990628d1883162882),(417,p 0xd9ab515292826890628d1483122082),(208,p 0xd9ab515292826890628b14830e1882),(208,p 0x18c60a1082)] ?_
  decide +kernel

theorem step6416 : Forces 14 118 9 [1,0,6,0,7,0,0,4,0,0,8,2,3] [] Required := by
  refine priced 10002 [(480,p 0x6db31282a990628d1883162882),(121,p 0x6db312826890628d1883162882),(435,p 0x6d5252826890628d1483122082),(30,p 0x6d325282278c628b10830e1882),(120,p 0x55325282278c628b10830e1882),(346,p 0x154c94a089e318a10840e1882),(30,p 0x154c94a089a318a10840e1882),(120,p 0x553252822318c10840e1882)] ?_
  decide +kernel

theorem step2815 : Forces 14 118 8 [1,0,6,0,7,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6410⟩, True.intro⟩, step6411⟩, True.intro⟩, step6412⟩, step6413⟩, True.intro⟩, step6414⟩, step6415⟩, step6416⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
