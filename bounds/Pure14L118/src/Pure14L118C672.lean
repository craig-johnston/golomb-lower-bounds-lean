import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18983 : Forces 14 118 10 [1,7,5,0,0,0,0,3,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a278c41852082902),(2,p 0x1b6d529282689e68841842082102),(2,p 0x1b55325282279a2108)] ?_
  decide +kernel

theorem step18984 : Forces 14 118 10 [1,7,5,9,0,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 10000 [(222,p 0xdb6a94941344f18a40a51852882942),(667,p 0x1b65529282279a2948),(444,p 0x1b55325282279a2948),(667,p 0x1b55325282269a2948),(889,p 0x175532528226962948),(1111,p 0x5d54c94a089a294a)] ?_
  decide +kernel

theorem step35855 : Forces 14 118 11 [1,7,5,0,9,0,0,3,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step35856 : Forces 14 118 11 [1,7,5,10,9,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step68046 : Forces 14 118 12 [1,7,5,0,9,10,0,3,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step68047 : Forces 14 118 12 [1,7,5,11,9,10,0,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step68048 : Forces 14 118 12 [1,7,5,0,9,10,11,3,0,0,0,4,2] [] Required := by
  refine priced 9999 [(952,p 0x1b6d5292814938949868a41852082902),(1429,p 0x6d54c94a02108),(238,p 0xaa64a50)] ?_
  decide +kernel

theorem step68049 : Forces 14 118 12 [1,7,5,0,9,10,0,3,11,0,0,4,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a92730939478c41862083102),(333,p 0xd94a50839c2108),(1000,p 0xb94a50839c2108)] ?_
  decide +kernel

theorem step168638 : Forces 14 118 15 [1,7,5,0,9,10,0,3,0,11,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step168639 : Forces 14 118 15 [1,7,5,14,9,10,0,3,0,11,0,4,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step177836 : Forces 14 118 16 [1,7,5,0,9,10,14,3,0,11,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177837 : Forces 14 118 16 [1,7,5,15,9,10,14,3,0,11,0,4,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step183442 : Forces 14 118 17 [1,7,5,0,9,10,14,3,15,11,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183443 : Forces 14 118 17 [1,7,5,16,9,10,14,3,15,11,0,4,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step183444 : Forces 14 118 17 [1,7,5,0,9,10,14,3,15,11,16,4,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step177838 : Forces 14 118 16 [1,7,5,0,9,10,14,3,15,11,0,4,2] [] Required := by
  refine splitGap ?_ step183442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177839 : Forces 14 118 16 [1,7,5,0,9,10,14,3,0,11,15,4,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step168640 : Forces 14 118 15 [1,7,5,0,9,10,14,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step177836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177838⟩, True.intro⟩, step177839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177840 : Forces 14 118 16 [1,7,5,0,9,10,0,3,14,11,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177841 : Forces 14 118 16 [1,7,5,15,9,10,0,3,14,11,0,4,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step177842 : Forces 14 118 16 [1,7,5,0,9,10,15,3,14,11,0,4,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step177843 : Forces 14 118 16 [1,7,5,0,9,10,0,3,14,11,15,4,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step168641 : Forces 14 118 15 [1,7,5,0,9,10,0,3,14,11,0,4,2] [] Required := by
  refine splitGap ?_ step177840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177841⟩, True.intro⟩, True.intro⟩, step177842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168642 : Forces 14 118 15 [1,7,5,0,9,10,0,3,0,11,14,4,2] [] Required := by
  refine priced 9999 [(769,p 0x5cb4a0990730839468c41852082902),(2308,p 0x992940839c2108)] ?_
  decide +kernel

theorem step151059 : Forces 14 118 14 [1,7,5,0,9,10,0,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step168638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168639⟩, True.intro⟩, True.intro⟩, step168640⟩, True.intro⟩, step168641⟩, True.intro⟩, step168642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114542 : Forces 14 118 13 [1,7,5,0,9,10,0,3,0,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step151059
  decide +kernel

theorem step68050 : Forces 14 118 12 [1,7,5,0,9,10,0,3,0,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step114542
  decide +kernel

theorem step68051 : Forces 14 118 12 [1,7,5,0,9,10,0,3,0,0,11,4,2] [] Required := by
  refine priced 9998 [(714,p 0x1b5ca4a0990730839468c41852082902),(2143,p 0x2a992940839c2108),(714,p 0x2a992940739c2108),(2143,p 0x5294)] ?_
  decide +kernel

theorem step35857 : Forces 14 118 11 [1,7,5,0,9,10,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step68046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68047⟩, True.intro⟩, True.intro⟩, step68048⟩, True.intro⟩, step68049⟩, step68050⟩, step68051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35858 : Forces 14 118 11 [1,7,5,0,9,0,10,3,0,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step35859 : Forces 14 118 11 [1,7,5,0,9,0,0,3,10,0,0,4,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step68052 : Forces 14 118 12 [1,7,5,0,9,0,0,3,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step68053 : Forces 14 118 12 [1,7,5,11,9,0,0,3,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step168643 : Forces 14 118 15 [1,7,5,0,9,11,0,3,0,10,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step168644 : Forces 14 118 15 [1,7,5,14,9,11,0,3,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step177844 : Forces 14 118 16 [1,7,5,0,9,11,14,3,0,10,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177845 : Forces 14 118 16 [1,7,5,15,9,11,14,3,0,10,0,4,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step177846 : Forces 14 118 16 [1,7,5,0,9,11,14,3,15,10,0,4,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step177847 : Forces 14 118 16 [1,7,5,0,9,11,14,3,0,10,15,4,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step168645 : Forces 14 118 15 [1,7,5,0,9,11,14,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step177844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177846⟩, True.intro⟩, step177847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177848 : Forces 14 118 16 [1,7,5,0,9,11,0,3,14,10,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177849 : Forces 14 118 16 [1,7,5,15,9,11,0,3,14,10,0,4,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step183445 : Forces 14 118 17 [1,7,5,0,9,11,15,3,14,10,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183446 : Forces 14 118 17 [1,7,5,16,9,11,15,3,14,10,0,4,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step183447 : Forces 14 118 17 [1,7,5,0,9,11,15,3,14,10,16,4,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step177850 : Forces 14 118 16 [1,7,5,0,9,11,15,3,14,10,0,4,2] [] Required := by
  refine splitGap ?_ step183445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177851 : Forces 14 118 16 [1,7,5,0,9,11,0,3,14,10,15,4,2] [] Required := by
  refine priced 11 [(1,p 0xa92730839468c41852082902),(1,p 0x839c2108)] ?_
  decide +kernel

theorem step168646 : Forces 14 118 15 [1,7,5,0,9,11,0,3,14,10,0,4,2] [] Required := by
  refine splitGap ?_ step177848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177849⟩, True.intro⟩, True.intro⟩, step177850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168647 : Forces 14 118 15 [1,7,5,0,9,11,0,3,0,10,14,4,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step151060 : Forces 14 118 14 [1,7,5,0,9,11,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step168643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168644⟩, True.intro⟩, True.intro⟩, step168645⟩, True.intro⟩, step168646⟩, True.intro⟩, step168647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114543 : Forces 14 118 13 [1,7,5,0,9,11,0,3,0,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step151060
  decide +kernel

theorem step68054 : Forces 14 118 12 [1,7,5,0,9,11,0,3,0,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step114543
  decide +kernel

theorem step68055 : Forces 14 118 12 [1,7,5,0,9,0,11,3,0,10,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44831458a41842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step68056 : Forces 14 118 12 [1,7,5,0,9,0,0,3,11,10,0,4,2] [] Required := by
  refine priced 10005 [(81,p 0x366ad435691ab41554931478c41862083102),(326,p 0x366ad435691ab41554931468c41852082902),(569,p 0x366ad4316916b4154c831468c41852082902),(162,p 0x22318c)] ?_
  decide +kernel

theorem step68057 : Forces 14 118 12 [1,7,5,0,9,0,0,3,0,10,11,4,2] [] Required := by
  refine priced 10001 [(1667,p 0xa94941144631458841842082102),(1666,p 0x99294113463142108)] ?_
  decide +kernel

theorem step35860 : Forces 14 118 11 [1,7,5,0,9,0,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step68052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68053⟩, True.intro⟩, step68054⟩, step68055⟩, True.intro⟩, step68056⟩, True.intro⟩, step68057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35861 : Forces 14 118 11 [1,7,5,0,9,0,0,3,0,0,10,4,2] [] Required := by
  refine priced 4 [(1,p 0xba64a5044d18c5162106),(1,p 0x2a99294113463142108)] ?_
  decide +kernel

theorem step18985 : Forces 14 118 10 [1,7,5,0,9,0,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35856⟩, True.intro⟩, step35857⟩, step35858⟩, True.intro⟩, step35859⟩, step35860⟩, step35861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35862 : Forces 14 118 11 [1,7,5,0,0,9,0,3,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step35863 : Forces 14 118 11 [1,7,5,10,0,9,0,3,0,0,0,4,2] [] Required := by
  refine priced 10000 [(122,p 0x6db54a4a0992731118a40c51852882942),(244,p 0x1b6d529282641cc3c62902946),(488,p 0x1b6d529282641cc3462902946),(487,p 0x1b5d529282641cc3462902946),(244,p 0xdaea94941320e61a3148),(488,p 0xdaea9494111ce61a2948)] ?_
  decide +kernel

theorem step68058 : Forces 14 118 12 [1,7,5,0,10,9,0,3,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step68059 : Forces 14 118 12 [1,7,5,11,10,9,0,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step68060 : Forces 14 118 12 [1,7,5,0,10,9,11,3,0,0,0,4,2] [] Required := by
  refine priced 9999 [(952,p 0x1b6d5292814938949868a41852082902),(1429,p 0x6d54c94a02108),(238,p 0xaa64a50)] ?_
  decide +kernel

theorem step68061 : Forces 14 118 12 [1,7,5,0,10,9,0,3,11,0,0,4,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a92730939478c41862083102),(333,p 0xd94a50839c2108),(1000,p 0xb94a50839c2108)] ?_
  decide +kernel

theorem step168648 : Forces 14 118 15 [1,7,5,0,10,9,0,3,0,11,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step168649 : Forces 14 118 15 [1,7,5,14,10,9,0,3,0,11,0,4,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step177852 : Forces 14 118 16 [1,7,5,0,10,9,14,3,0,11,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177853 : Forces 14 118 16 [1,7,5,15,10,9,14,3,0,11,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step177854 : Forces 14 118 16 [1,7,5,0,10,9,14,3,15,11,0,4,2] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step177855 : Forces 14 118 16 [1,7,5,0,10,9,14,3,0,11,15,4,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step168650 : Forces 14 118 15 [1,7,5,0,10,9,14,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step177852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177854⟩, True.intro⟩, step177855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177856 : Forces 14 118 16 [1,7,5,0,10,9,0,3,14,11,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177857 : Forces 14 118 16 [1,7,5,15,10,9,0,3,14,11,0,4,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step183448 : Forces 14 118 17 [1,7,5,0,10,9,15,3,14,11,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183449 : Forces 14 118 17 [1,7,5,16,10,9,15,3,14,11,0,4,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step183450 : Forces 14 118 17 [1,7,5,0,10,9,15,3,14,11,16,4,2] [] Required := by
  refine collision 5 8 9 11 27 ?_
  decide +kernel

theorem step177858 : Forces 14 118 16 [1,7,5,0,10,9,15,3,14,11,0,4,2] [] Required := by
  refine splitGap ?_ step183448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177859 : Forces 14 118 16 [1,7,5,0,10,9,0,3,14,11,15,4,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step168651 : Forces 14 118 15 [1,7,5,0,10,9,0,3,14,11,0,4,2] [] Required := by
  refine splitGap ?_ step177856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177857⟩, True.intro⟩, True.intro⟩, step177858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168652 : Forces 14 118 15 [1,7,5,0,10,9,0,3,0,11,14,4,2] [] Required := by
  refine priced 2 [(1,p 0x264a5020e7122106)] ?_
  decide +kernel

theorem step151061 : Forces 14 118 14 [1,7,5,0,10,9,0,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step168648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168649⟩, True.intro⟩, True.intro⟩, step168650⟩, True.intro⟩, step168651⟩, True.intro⟩, step168652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114544 : Forces 14 118 13 [1,7,5,0,10,9,0,3,0,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step151061
  decide +kernel

theorem step68062 : Forces 14 118 12 [1,7,5,0,10,9,0,3,0,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step114544
  decide +kernel

theorem step68063 : Forces 14 118 12 [1,7,5,0,10,9,0,3,0,0,11,4,2] [] Required := by
  refine priced 9998 [(714,p 0x1b5ca4a0990730839468c41852082902),(2143,p 0x2a992940839c2108),(714,p 0x2a992940739c2108),(2143,p 0x5294)] ?_
  decide +kernel

theorem step35864 : Forces 14 118 11 [1,7,5,0,10,9,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step68058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68059⟩, True.intro⟩, True.intro⟩, step68060⟩, True.intro⟩, step68061⟩, step68062⟩, step68063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35865 : Forces 14 118 11 [1,7,5,0,0,9,10,3,0,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step35866 : Forces 14 118 11 [1,7,5,0,0,9,0,3,10,0,0,4,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step68064 : Forces 14 118 12 [1,7,5,0,0,9,0,3,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step68065 : Forces 14 118 12 [1,7,5,11,0,9,0,3,0,10,0,4,2] [] Required := by
  refine priced 9999 [(244,p 0x366ad454a4a0a92731118a40c51852882942),(1341,p 0xd9ab51529282641cc3462902946),(122,p 0x6cb5a8a94941320e61a2948),(488,p 0x992940739c294a)] ?_
  decide +kernel

theorem step168653 : Forces 14 118 15 [1,7,5,0,11,9,0,3,0,10,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step168654 : Forces 14 118 15 [1,7,5,14,11,9,0,3,0,10,0,4,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51529282241cc)] ?_
  decide +kernel

theorem step177860 : Forces 14 118 16 [1,7,5,0,11,9,14,3,0,10,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177861 : Forces 14 118 16 [1,7,5,15,11,9,14,3,0,10,0,4,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step183451 : Forces 14 118 17 [1,7,5,0,11,9,14,3,15,10,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183452 : Forces 14 118 17 [1,7,5,16,11,9,14,3,15,10,0,4,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step183453 : Forces 14 118 17 [1,7,5,0,11,9,14,3,15,10,16,4,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step177862 : Forces 14 118 16 [1,7,5,0,11,9,14,3,15,10,0,4,2] [] Required := by
  refine splitGap ?_ step183451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177863 : Forces 14 118 16 [1,7,5,0,11,9,14,3,0,10,15,4,2] [] Required := by
  refine priced 5 [(1,p 0xa94940949c58841842082102)] ?_
  decide +kernel

theorem step168655 : Forces 14 118 15 [1,7,5,0,11,9,14,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step177860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177862⟩, True.intro⟩, step177863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177864 : Forces 14 118 16 [1,7,5,0,11,9,0,3,14,10,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177865 : Forces 14 118 16 [1,7,5,15,11,9,0,3,14,10,0,4,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step177866 : Forces 14 118 16 [1,7,5,0,11,9,15,3,14,10,0,4,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step183454 : Forces 14 118 17 [1,7,5,0,11,9,0,3,14,10,15,4,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step183455 : Forces 14 118 17 [1,7,5,16,11,9,0,3,14,10,15,4,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step183456 : Forces 14 118 17 [1,7,5,0,11,9,16,3,14,10,15,4,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step177867 : Forces 14 118 16 [1,7,5,0,11,9,0,3,14,10,15,4,2] [] Required := by
  refine splitGap ?_ step183454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183455⟩, True.intro⟩, True.intro⟩, step183456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168656 : Forces 14 118 15 [1,7,5,0,11,9,0,3,14,10,0,4,2] [] Required := by
  refine splitGap ?_ step177864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177865⟩, True.intro⟩, True.intro⟩, step177866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168657 : Forces 14 118 15 [1,7,5,0,11,9,0,3,0,10,14,4,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step151062 : Forces 14 118 14 [1,7,5,0,11,9,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step168653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168654⟩, True.intro⟩, True.intro⟩, step168655⟩, True.intro⟩, step168656⟩, True.intro⟩, step168657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114545 : Forces 14 118 13 [1,7,5,0,11,9,0,3,0,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step151062
  decide +kernel

theorem step68066 : Forces 14 118 12 [1,7,5,0,11,9,0,3,0,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step114545
  decide +kernel

theorem step68067 : Forces 14 118 12 [1,7,5,0,0,9,11,3,0,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a2a525025271e58841842082102),(1,p 0x1b2d6a2a525025271a58841842082102),(3,p 0x294a)] ?_
  decide +kernel

theorem step68068 : Forces 14 118 12 [1,7,5,0,0,9,0,3,11,10,0,4,2] [] Required := by
  refine priced 10001 [(1429,p 0xd96b51320e61a58841842082102),(1428,p 0x1ab58839c6922106),(2857,p 0x294a)] ?_
  decide +kernel

theorem step68069 : Forces 14 118 12 [1,7,5,0,0,9,0,3,0,10,11,4,2] [] Required := by
  refine priced 10001 [(1667,p 0xa94941120e61a58841842082102),(833,p 0x2a52504483986922106),(3333,p 0x294a)] ?_
  decide +kernel

theorem step35867 : Forces 14 118 11 [1,7,5,0,0,9,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step68064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68065⟩, step68066⟩, True.intro⟩, step68067⟩, True.intro⟩, step68068⟩, True.intro⟩, step68069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35868 : Forces 14 118 11 [1,7,5,0,0,9,0,3,0,0,10,4,2] [] Required := by
  refine priced 10001 [(417,p 0x36b94941120e61a68841842082102),(416,p 0x36a92941120e61a68841842082102),(1667,p 0xba64a504473986922106),(1667,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step18986 : Forces 14 118 10 [1,7,5,0,0,9,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35863⟩, step35864⟩, True.intro⟩, step35865⟩, True.intro⟩, step35866⟩, step35867⟩, step35868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18987 : Forces 14 118 10 [1,7,5,0,0,0,9,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step18988 : Forces 14 118 10 [1,7,5,0,0,0,0,3,9,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step35869 : Forces 14 118 11 [1,7,5,0,0,0,0,3,0,9,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step35870 : Forces 14 118 11 [1,7,5,10,0,0,0,3,0,9,0,4,2] [] Required := by
  refine priced 10001 [(444,p 0x6cd5a8b96941545118a40a51852882942),(112,p 0x6cd5a8b96941544f18a40a51852882942),(333,p 0x6cd5a8a94941544f18a40a51852882942),(111,p 0x6cd5a8a94941544d14a40a51852882942),(444,p 0xd9ab51529282689a2948),(223,p 0x16b5952528226962948)] ?_
  decide +kernel

theorem step68070 : Forces 14 118 12 [1,7,5,0,10,0,0,3,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step68071 : Forces 14 118 12 [1,7,5,11,10,0,0,3,0,9,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step168658 : Forces 14 118 15 [1,7,5,0,10,11,0,3,0,9,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step168659 : Forces 14 118 15 [1,7,5,14,10,11,0,3,0,9,0,4,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51529282241cc)] ?_
  decide +kernel

theorem step168660 : Forces 14 118 15 [1,7,5,0,10,11,14,3,0,9,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c58a41842082102)] ?_
  decide +kernel

theorem step177868 : Forces 14 118 16 [1,7,5,0,10,11,0,3,14,9,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177869 : Forces 14 118 16 [1,7,5,15,10,11,0,3,14,9,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x366ad44c839839ca)] ?_
  decide +kernel

theorem step177870 : Forces 14 118 16 [1,7,5,0,10,11,15,3,14,9,0,4,2] [] Required := by
  refine collision 5 7 7 10 26 ?_
  decide +kernel

theorem step177871 : Forces 14 118 16 [1,7,5,0,10,11,0,3,14,9,15,4,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step168661 : Forces 14 118 15 [1,7,5,0,10,11,0,3,14,9,0,4,2] [] Required := by
  refine splitGap ?_ step177868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177869⟩, True.intro⟩, True.intro⟩, step177870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168662 : Forces 14 118 15 [1,7,5,0,10,11,0,3,0,9,14,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x2a52504c839858a41842082102),(1428,p 0x992940839c2108)] ?_
  decide +kernel

theorem step151063 : Forces 14 118 14 [1,7,5,0,10,11,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step168658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168659⟩, True.intro⟩, True.intro⟩, step168660⟩, True.intro⟩, step168661⟩, True.intro⟩, step168662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114546 : Forces 14 118 13 [1,7,5,0,10,11,0,3,0,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step151063
  decide +kernel

theorem step68072 : Forces 14 118 12 [1,7,5,0,10,11,0,3,0,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step114546
  decide +kernel

theorem step68073 : Forces 14 118 12 [1,7,5,0,10,0,11,3,0,9,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44831458a41842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step68074 : Forces 14 118 12 [1,7,5,0,10,0,0,3,11,9,0,4,2] [] Required := by
  refine priced 10005 [(81,p 0x366ad435691ab41554931478c41862083102),(326,p 0x366ad435691ab41554931468c41852082902),(569,p 0x366ad4316916b4154c831468c41852082902),(162,p 0x22318c)] ?_
  decide +kernel

theorem step68075 : Forces 14 118 12 [1,7,5,0,10,0,0,3,0,9,11,4,2] [] Required := by
  refine priced 10001 [(1667,p 0xa94941144631458841842082102),(1666,p 0x99294113463142108)] ?_
  decide +kernel

theorem step35871 : Forces 14 118 11 [1,7,5,0,10,0,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step68070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68071⟩, True.intro⟩, step68072⟩, step68073⟩, True.intro⟩, step68074⟩, True.intro⟩, step68075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68076 : Forces 14 118 12 [1,7,5,0,0,10,0,3,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step68077 : Forces 14 118 12 [1,7,5,11,0,10,0,3,0,9,0,4,2] [] Required := by
  refine priced 9999 [(244,p 0x366ad454a4a0a92731118a40c51852882942),(1341,p 0xd9ab51529282641cc3462902946),(122,p 0x6cb5a8a94941320e61a2948),(488,p 0x992940739c294a)] ?_
  decide +kernel

theorem step168663 : Forces 14 118 15 [1,7,5,0,11,10,0,3,0,9,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step168664 : Forces 14 118 15 [1,7,5,14,11,10,0,3,0,9,0,4,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51529282241cc)] ?_
  decide +kernel

theorem step168665 : Forces 14 118 15 [1,7,5,0,11,10,14,3,0,9,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c58a41842082102)] ?_
  decide +kernel

theorem step177872 : Forces 14 118 16 [1,7,5,0,11,10,0,3,14,9,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177873 : Forces 14 118 16 [1,7,5,15,11,10,0,3,14,9,0,4,2] [] Required := by
  refine collision 3 5 7 10 26 ?_
  decide +kernel

theorem step183457 : Forces 14 118 17 [1,7,5,0,11,10,15,3,14,9,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183458 : Forces 14 118 17 [1,7,5,16,11,10,15,3,14,9,0,4,2] [] Required := by
  refine collision 2 5 6 9 32 ?_
  decide +kernel

theorem step183459 : Forces 14 118 17 [1,7,5,0,11,10,15,3,14,9,16,4,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step177874 : Forces 14 118 16 [1,7,5,0,11,10,15,3,14,9,0,4,2] [] Required := by
  refine splitGap ?_ step183457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177875 : Forces 14 118 16 [1,7,5,0,11,10,0,3,14,9,15,4,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step168666 : Forces 14 118 15 [1,7,5,0,11,10,0,3,14,9,0,4,2] [] Required := by
  refine splitGap ?_ step177872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177873⟩, True.intro⟩, True.intro⟩, step177874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168667 : Forces 14 118 15 [1,7,5,0,11,10,0,3,0,9,14,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x2a52504c839858a41842082102),(1428,p 0x992940839c2108)] ?_
  decide +kernel

theorem step151064 : Forces 14 118 14 [1,7,5,0,11,10,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step168663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168664⟩, True.intro⟩, True.intro⟩, step168665⟩, True.intro⟩, step168666⟩, True.intro⟩, step168667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114547 : Forces 14 118 13 [1,7,5,0,11,10,0,3,0,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step151064
  decide +kernel

theorem step68078 : Forces 14 118 12 [1,7,5,0,11,10,0,3,0,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step114547
  decide +kernel

theorem step68079 : Forces 14 118 12 [1,7,5,0,0,10,11,3,0,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a2a525025271e58841842082102),(1,p 0x1b2d6a2a525025271a58841842082102),(3,p 0x294a)] ?_
  decide +kernel

theorem step68080 : Forces 14 118 12 [1,7,5,0,0,10,0,3,11,9,0,4,2] [] Required := by
  refine priced 10001 [(1429,p 0xd96b51320e61a58841842082102),(1428,p 0x1ab58839c6922106),(2857,p 0x294a)] ?_
  decide +kernel

theorem step68081 : Forces 14 118 12 [1,7,5,0,0,10,0,3,0,9,11,4,2] [] Required := by
  refine priced 10001 [(1667,p 0xa94941120e61a58841842082102),(833,p 0x2a52504483986922106),(3333,p 0x294a)] ?_
  decide +kernel

theorem step35872 : Forces 14 118 11 [1,7,5,0,0,10,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step68076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68077⟩, step68078⟩, True.intro⟩, step68079⟩, True.intro⟩, step68080⟩, True.intro⟩, step68081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35873 : Forces 14 118 11 [1,7,5,0,0,0,10,3,0,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step35874 : Forces 14 118 11 [1,7,5,0,0,0,0,3,10,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step35875 : Forces 14 118 11 [1,7,5,0,0,0,0,3,0,9,10,4,2] [] Required := by
  refine priced 10000 [(526,p 0x1529282689e68841842082102),(1053,p 0x1529282279a58841842082102),(526,p 0x1325282279a2108),(1053,p 0x1325282269a2108)] ?_
  decide +kernel

theorem step18989 : Forces 14 118 10 [1,7,5,0,0,0,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step35869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35870⟩, step35871⟩, step35872⟩, step35873⟩, True.intro⟩, step35874⟩, True.intro⟩, step35875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18990 : Forces 14 118 10 [1,7,5,0,0,0,0,3,0,0,9,4,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step9885 : Forces 14 118 9 [1,7,5,0,0,0,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step18983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18984⟩, step18985⟩, step18986⟩, step18987⟩, True.intro⟩, step18988⟩, step18989⟩, step18990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4185 : Forces 14 118 8 [1,7,5,0,0,0,0,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step9885
  decide +kernel

theorem step4186 : Forces 14 118 8 [1,0,5,7,0,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 9998 [(318,p 0x1b6db35282aaa641481ca31a3082),(19,p 0x1b6d529282689a314818a3162882),(805,p 0x1b6d529282689a314814a3122082),(94,p 0x1b55529282689a294814a3122082),(37,p 0x36aa64a5044f18a50e1882),(281,p 0x36aa64a5044d14a50e1882)] ?_
  decide +kernel

end Pure14L118
