import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37871 : Forces 14 118 11 [1,6,0,0,4,8,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step71424 : Forces 14 118 12 [1,6,10,0,4,8,0,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step71425 : Forces 14 118 12 [1,6,10,11,4,8,0,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step71426 : Forces 14 118 12 [1,6,10,0,4,8,11,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(513,p 0x36d9aa495290712830941478c41862083102),(1538,p 0xdaa52924c841c2908),(257,p 0x36a94a4884202108),(1282,p 0x5294)] ?_
  decide +kernel

theorem step152847 : Forces 14 118 14 [1,6,10,0,4,8,0,11,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step152848 : Forces 14 118 14 [1,6,10,13,4,8,0,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step169724 : Forces 14 118 15 [1,6,10,0,4,8,13,11,9,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step169725 : Forces 14 118 15 [1,6,10,14,4,8,13,11,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step178662 : Forces 14 118 16 [1,6,10,0,4,8,13,11,9,14,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178663 : Forces 14 118 16 [1,6,10,15,4,8,13,11,9,14,0,3,2] [] Required := by
  refine collision 0 4 5 8 32 ?_
  decide +kernel

theorem step178664 : Forces 14 118 16 [1,6,10,0,4,8,13,11,9,14,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step169726 : Forces 14 118 15 [1,6,10,0,4,8,13,11,9,14,0,3,2] [] Required := by
  refine splitGap ?_ step178662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169727 : Forces 14 118 15 [1,6,10,0,4,8,13,11,9,0,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step152849 : Forces 14 118 14 [1,6,10,0,4,8,13,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step169724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169726⟩, step169727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169728 : Forces 14 118 15 [1,6,10,0,4,8,0,11,9,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169729 : Forces 14 118 15 [1,6,10,14,4,8,0,11,9,13,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step169730 : Forces 14 118 15 [1,6,10,0,4,8,14,11,9,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step169731 : Forces 14 118 15 [1,6,10,0,4,8,0,11,9,13,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step152850 : Forces 14 118 14 [1,6,10,0,4,8,0,11,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step169728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169729⟩, True.intro⟩, True.intro⟩, step169730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152851 : Forces 14 118 14 [1,6,10,0,4,8,0,11,9,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118168 : Forces 14 118 13 [1,6,10,0,4,8,0,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step152847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152848⟩, True.intro⟩, True.intro⟩, step152849⟩, True.intro⟩, True.intro⟩, step152850⟩, step152851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71427 : Forces 14 118 12 [1,6,10,0,4,8,0,11,9,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118168
  decide +kernel

theorem step152852 : Forces 14 118 14 [1,6,10,0,4,8,0,0,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step152853 : Forces 14 118 14 [1,6,10,13,4,8,0,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step169732 : Forces 14 118 15 [1,6,10,0,4,8,13,0,9,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step169733 : Forces 14 118 15 [1,6,10,14,4,8,13,0,9,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step178665 : Forces 14 118 16 [1,6,10,0,4,8,13,14,9,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178666 : Forces 14 118 16 [1,6,10,15,4,8,13,14,9,11,0,3,2] [] Required := by
  refine collision 0 5 6 9 36 ?_
  decide +kernel

theorem step178667 : Forces 14 118 16 [1,6,10,0,4,8,13,14,9,11,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step169734 : Forces 14 118 15 [1,6,10,0,4,8,13,14,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step178665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169735 : Forces 14 118 15 [1,6,10,0,4,8,13,0,9,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step152854 : Forces 14 118 14 [1,6,10,0,4,8,13,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step169732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169734⟩, True.intro⟩, True.intro⟩, step169735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169736 : Forces 14 118 15 [1,6,10,0,4,8,0,13,9,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169737 : Forces 14 118 15 [1,6,10,14,4,8,0,13,9,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step169738 : Forces 14 118 15 [1,6,10,0,4,8,14,13,9,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step169739 : Forces 14 118 15 [1,6,10,0,4,8,0,13,9,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step152855 : Forces 14 118 14 [1,6,10,0,4,8,0,13,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step169736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169737⟩, True.intro⟩, True.intro⟩, step169738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152856 : Forces 14 118 14 [1,6,10,0,4,8,0,0,9,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118169 : Forces 14 118 13 [1,6,10,0,4,8,0,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step152852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152853⟩, True.intro⟩, True.intro⟩, step152854⟩, step152855⟩, True.intro⟩, True.intro⟩, step152856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71428 : Forces 14 118 12 [1,6,10,0,4,8,0,0,9,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118169
  decide +kernel

theorem step71429 : Forces 14 118 12 [1,6,10,0,4,8,0,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step37872 : Forces 14 118 11 [1,6,10,0,4,8,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71425⟩, True.intro⟩, True.intro⟩, step71426⟩, step71427⟩, True.intro⟩, step71428⟩, step71429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37873 : Forces 14 118 11 [1,6,0,10,4,8,0,0,9,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step71430 : Forces 14 118 12 [1,6,0,0,4,8,10,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step71431 : Forces 14 118 12 [1,6,11,0,4,8,10,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step71432 : Forces 14 118 12 [1,6,0,11,4,8,10,0,9,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x36d9aa49729071283094144a083c618830c2),(2,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step71433 : Forces 14 118 12 [1,6,0,0,4,8,10,11,9,0,0,3,2] [] Required := by
  refine priced 9997 [(526,p 0x36d9aa48d520528e294614a2913c618830c2),(1053,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step152857 : Forces 14 118 14 [1,6,0,0,4,8,10,0,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step152858 : Forces 14 118 14 [1,6,13,0,4,8,10,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step152859 : Forces 14 118 14 [1,6,0,13,4,8,10,0,9,11,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a34518828c2),(278,p 0xd9ab50d5a4a948389418420a24418820c2)] ?_
  decide +kernel

theorem step152860 : Forces 14 118 14 [1,6,0,0,4,8,10,13,9,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step152861 : Forces 14 118 14 [1,6,0,0,4,8,10,0,9,11,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step118170 : Forces 14 118 13 [1,6,0,0,4,8,10,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step152857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152858⟩, step152859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152860⟩, True.intro⟩, True.intro⟩, step152861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71434 : Forces 14 118 12 [1,6,0,0,4,8,10,0,9,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118170
  decide +kernel

theorem step71435 : Forces 14 118 12 [1,6,0,0,4,8,10,0,9,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step37874 : Forces 14 118 11 [1,6,0,0,4,8,10,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71431⟩, step71432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71433⟩, True.intro⟩, step71434⟩, step71435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71436 : Forces 14 118 12 [1,6,0,0,4,8,0,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step152862 : Forces 14 118 14 [1,6,11,0,4,8,0,10,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step152863 : Forces 14 118 14 [1,6,11,13,4,8,0,10,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step169740 : Forces 14 118 15 [1,6,11,0,4,8,13,10,9,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step169741 : Forces 14 118 15 [1,6,11,14,4,8,13,10,9,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step169742 : Forces 14 118 15 [1,6,11,0,4,8,13,10,9,14,0,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step169743 : Forces 14 118 15 [1,6,11,0,4,8,13,10,9,0,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step152864 : Forces 14 118 14 [1,6,11,0,4,8,13,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step169740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169742⟩, step169743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169744 : Forces 14 118 15 [1,6,11,0,4,8,0,10,9,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169745 : Forces 14 118 15 [1,6,11,14,4,8,0,10,9,13,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step169746 : Forces 14 118 15 [1,6,11,0,4,8,14,10,9,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step169747 : Forces 14 118 15 [1,6,11,0,4,8,0,10,9,13,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step152865 : Forces 14 118 14 [1,6,11,0,4,8,0,10,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step169744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169745⟩, True.intro⟩, True.intro⟩, step169746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152866 : Forces 14 118 14 [1,6,11,0,4,8,0,10,9,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118171 : Forces 14 118 13 [1,6,11,0,4,8,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step152862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152863⟩, True.intro⟩, True.intro⟩, step152864⟩, True.intro⟩, True.intro⟩, step152865⟩, step152866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71437 : Forces 14 118 12 [1,6,11,0,4,8,0,10,9,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118171
  decide +kernel

theorem step71438 : Forces 14 118 12 [1,6,0,11,4,8,0,10,9,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step71439 : Forces 14 118 12 [1,6,0,0,4,8,11,10,9,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step71440 : Forces 14 118 12 [1,6,0,0,4,8,0,10,9,11,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step152867 : Forces 14 118 14 [1,6,0,0,4,8,0,10,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step152868 : Forces 14 118 14 [1,6,13,0,4,8,0,10,9,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step152869 : Forces 14 118 14 [1,6,0,13,4,8,0,10,9,0,11,3,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa48d520992730939441c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step178668 : Forces 14 118 16 [1,6,0,0,4,8,13,10,9,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step178669 : Forces 14 118 16 [1,6,15,0,4,8,13,10,9,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step178670 : Forces 14 118 16 [1,6,0,15,4,8,13,10,9,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178671 : Forces 14 118 16 [1,6,0,0,4,8,13,10,9,15,11,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step169748 : Forces 14 118 15 [1,6,0,0,4,8,13,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step178668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178669⟩, step178670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152870 : Forces 14 118 14 [1,6,0,0,4,8,13,10,9,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169748
  decide +kernel

theorem step152871 : Forces 14 118 14 [1,6,0,0,4,8,0,10,9,13,11,3,2] [] Required := by
  refine priced 11 [(1,p 0x1524e612728f34518828c2)] ?_
  decide +kernel

theorem step118172 : Forces 14 118 13 [1,6,0,0,4,8,0,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step152867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152868⟩, step152869⟩, True.intro⟩, True.intro⟩, step152870⟩, True.intro⟩, True.intro⟩, step152871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71441 : Forces 14 118 12 [1,6,0,0,4,8,0,10,9,0,11,3,2] [] Required := by
  refine advance 4 6 ?_ step118172
  decide +kernel

theorem step37875 : Forces 14 118 11 [1,6,0,0,4,8,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71437⟩, step71438⟩, True.intro⟩, True.intro⟩, step71439⟩, True.intro⟩, True.intro⟩, step71440⟩, step71441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71442 : Forces 14 118 12 [1,6,0,0,4,8,0,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step152872 : Forces 14 118 14 [1,6,11,0,4,8,0,0,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step152873 : Forces 14 118 14 [1,6,11,13,4,8,0,0,9,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step169749 : Forces 14 118 15 [1,6,11,0,4,8,13,0,9,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step169750 : Forces 14 118 15 [1,6,11,14,4,8,13,0,9,10,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step178672 : Forces 14 118 16 [1,6,11,0,4,8,13,14,9,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178673 : Forces 14 118 16 [1,6,11,15,4,8,13,14,9,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step178674 : Forces 14 118 16 [1,6,11,0,4,8,13,14,9,10,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step169751 : Forces 14 118 15 [1,6,11,0,4,8,13,14,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step178672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169752 : Forces 14 118 15 [1,6,11,0,4,8,13,0,9,10,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step152874 : Forces 14 118 14 [1,6,11,0,4,8,13,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step169749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169751⟩, True.intro⟩, True.intro⟩, step169752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169753 : Forces 14 118 15 [1,6,11,0,4,8,0,13,9,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169754 : Forces 14 118 15 [1,6,11,14,4,8,0,13,9,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step169755 : Forces 14 118 15 [1,6,11,0,4,8,14,13,9,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step169756 : Forces 14 118 15 [1,6,11,0,4,8,0,13,9,10,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step152875 : Forces 14 118 14 [1,6,11,0,4,8,0,13,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step169753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169754⟩, True.intro⟩, True.intro⟩, step169755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152876 : Forces 14 118 14 [1,6,11,0,4,8,0,0,9,10,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118173 : Forces 14 118 13 [1,6,11,0,4,8,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step152872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152873⟩, True.intro⟩, True.intro⟩, step152874⟩, step152875⟩, True.intro⟩, True.intro⟩, step152876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71443 : Forces 14 118 12 [1,6,11,0,4,8,0,0,9,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118173
  decide +kernel

theorem step71444 : Forces 14 118 12 [1,6,0,11,4,8,0,0,9,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step71445 : Forces 14 118 12 [1,6,0,0,4,8,11,0,9,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step71446 : Forces 14 118 12 [1,6,0,0,4,8,0,11,9,10,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step71447 : Forces 14 118 12 [1,6,0,0,4,8,0,0,9,10,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x4d11ce60e728d24318818c2)] ?_
  decide +kernel

theorem step37876 : Forces 14 118 11 [1,6,0,0,4,8,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step71442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71443⟩, step71444⟩, True.intro⟩, True.intro⟩, step71445⟩, step71446⟩, True.intro⟩, True.intro⟩, step71447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37877 : Forces 14 118 11 [1,6,0,0,4,8,0,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a5111ce71218c6)] ?_
  decide +kernel

theorem step20400 : Forces 14 118 10 [1,6,0,0,4,8,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step37871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37872⟩, step37873⟩, True.intro⟩, True.intro⟩, step37874⟩, step37875⟩, True.intro⟩, step37876⟩, step37877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37878 : Forces 14 118 11 [1,6,0,0,4,8,0,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step71448 : Forces 14 118 12 [1,6,10,0,4,8,0,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step71449 : Forces 14 118 12 [1,6,10,11,4,8,0,0,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step152877 : Forces 14 118 14 [1,6,10,0,4,8,11,0,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step152878 : Forces 14 118 14 [1,6,10,13,4,8,11,0,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step169757 : Forces 14 118 15 [1,6,10,0,4,8,11,13,0,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step169758 : Forces 14 118 15 [1,6,10,14,4,8,11,13,0,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step169759 : Forces 14 118 15 [1,6,10,0,4,8,11,13,14,9,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step169760 : Forces 14 118 15 [1,6,10,0,4,8,11,13,0,9,14,3,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step152879 : Forces 14 118 14 [1,6,10,0,4,8,11,13,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step169757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169759⟩, True.intro⟩, step169760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169761 : Forces 14 118 15 [1,6,10,0,4,8,11,0,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step169762 : Forces 14 118 15 [1,6,10,14,4,8,11,0,13,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step178675 : Forces 14 118 16 [1,6,10,0,4,8,11,14,13,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178676 : Forces 14 118 16 [1,6,10,15,4,8,11,14,13,9,0,3,2] [] Required := by
  refine collision 0 5 7 10 36 ?_
  decide +kernel

theorem step178677 : Forces 14 118 16 [1,6,10,0,4,8,11,14,13,9,15,3,2] [] Required := by
  refine collision 7 9 9 12 27 ?_
  decide +kernel

theorem step169763 : Forces 14 118 15 [1,6,10,0,4,8,11,14,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step178675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169764 : Forces 14 118 15 [1,6,10,0,4,8,11,0,13,9,14,3,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step152880 : Forces 14 118 14 [1,6,10,0,4,8,11,0,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step169761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169763⟩, True.intro⟩, True.intro⟩, step169764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152881 : Forces 14 118 14 [1,6,10,0,4,8,11,0,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118174 : Forces 14 118 13 [1,6,10,0,4,8,11,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step152877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152879⟩, step152880⟩, True.intro⟩, step152881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71450 : Forces 14 118 12 [1,6,10,0,4,8,11,0,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118174
  decide +kernel

theorem step152882 : Forces 14 118 14 [1,6,10,0,4,8,0,11,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step152883 : Forces 14 118 14 [1,6,10,13,4,8,0,11,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step169765 : Forces 14 118 15 [1,6,10,0,4,8,13,11,0,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step169766 : Forces 14 118 15 [1,6,10,14,4,8,13,11,0,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step169767 : Forces 14 118 15 [1,6,10,0,4,8,13,11,14,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step169768 : Forces 14 118 15 [1,6,10,0,4,8,13,11,0,9,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step152884 : Forces 14 118 14 [1,6,10,0,4,8,13,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step169765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169767⟩, True.intro⟩, step169768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169769 : Forces 14 118 15 [1,6,10,0,4,8,0,11,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169770 : Forces 14 118 15 [1,6,10,14,4,8,0,11,13,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step169771 : Forces 14 118 15 [1,6,10,0,4,8,14,11,13,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step169772 : Forces 14 118 15 [1,6,10,0,4,8,0,11,13,9,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step152885 : Forces 14 118 14 [1,6,10,0,4,8,0,11,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step169769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169770⟩, True.intro⟩, True.intro⟩, step169771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152886 : Forces 14 118 14 [1,6,10,0,4,8,0,11,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118175 : Forces 14 118 13 [1,6,10,0,4,8,0,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step152882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152883⟩, True.intro⟩, True.intro⟩, step152884⟩, True.intro⟩, step152885⟩, True.intro⟩, step152886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71451 : Forces 14 118 12 [1,6,10,0,4,8,0,11,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118175
  decide +kernel

theorem step152887 : Forces 14 118 14 [1,6,10,0,4,8,0,0,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step152888 : Forces 14 118 14 [1,6,10,13,4,8,0,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step169773 : Forces 14 118 15 [1,6,10,0,4,8,13,0,11,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step169774 : Forces 14 118 15 [1,6,10,14,4,8,13,0,11,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step169775 : Forces 14 118 15 [1,6,10,0,4,8,13,14,11,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step169776 : Forces 14 118 15 [1,6,10,0,4,8,13,0,11,9,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step152889 : Forces 14 118 14 [1,6,10,0,4,8,13,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step169773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169775⟩, True.intro⟩, True.intro⟩, step169776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169777 : Forces 14 118 15 [1,6,10,0,4,8,0,13,11,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169778 : Forces 14 118 15 [1,6,10,14,4,8,0,13,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step178678 : Forces 14 118 16 [1,6,10,0,4,8,14,13,11,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178679 : Forces 14 118 16 [1,6,10,15,4,8,14,13,11,9,0,3,2] [] Required := by
  refine collision 3 6 6 8 27 ?_
  decide +kernel

theorem step178680 : Forces 14 118 16 [1,6,10,0,4,8,14,13,11,9,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step169779 : Forces 14 118 15 [1,6,10,0,4,8,14,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step178678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169780 : Forces 14 118 15 [1,6,10,0,4,8,0,13,11,9,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step152890 : Forces 14 118 14 [1,6,10,0,4,8,0,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step169777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169778⟩, True.intro⟩, True.intro⟩, step169779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152891 : Forces 14 118 14 [1,6,10,0,4,8,0,0,11,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118176 : Forces 14 118 13 [1,6,10,0,4,8,0,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step152887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152888⟩, True.intro⟩, True.intro⟩, step152889⟩, step152890⟩, True.intro⟩, True.intro⟩, step152891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71452 : Forces 14 118 12 [1,6,10,0,4,8,0,0,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118176
  decide +kernel

theorem step71453 : Forces 14 118 12 [1,6,10,0,4,8,0,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step37879 : Forces 14 118 11 [1,6,10,0,4,8,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step71448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71449⟩, True.intro⟩, True.intro⟩, step71450⟩, step71451⟩, step71452⟩, True.intro⟩, step71453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37880 : Forces 14 118 11 [1,6,0,10,4,8,0,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x6cd5a8daea92730839439c834518828c2),(333,p 0x6cd5a8daa990730839439c834518828c2),(167,p 0x316b2239ce)] ?_
  decide +kernel

theorem step71454 : Forces 14 118 12 [1,6,0,0,4,8,10,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step71455 : Forces 14 118 12 [1,6,11,0,4,8,10,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step71456 : Forces 14 118 12 [1,6,0,11,4,8,10,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(885,p 0x366ad46d52907128308414420834518828c2),(88,p 0xd9ab51954941c420c2c418820c2),(89,p 0xd9ab5154c841c420c24418820c2),(265,p 0x356b264210)] ?_
  decide +kernel

theorem step152892 : Forces 14 118 14 [1,6,0,0,4,8,10,11,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step169781 : Forces 14 118 15 [1,6,13,0,4,8,10,11,0,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step169782 : Forces 14 118 15 [1,6,13,14,4,8,10,11,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step178681 : Forces 14 118 16 [1,6,13,0,4,8,10,11,14,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178682 : Forces 14 118 16 [1,6,13,15,4,8,10,11,14,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 34 ?_
  decide +kernel

theorem step178683 : Forces 14 118 16 [1,6,13,0,4,8,10,11,14,9,15,3,2] [] Required := by
  refine collision 0 3 10 13 20 ?_
  decide +kernel

theorem step169783 : Forces 14 118 15 [1,6,13,0,4,8,10,11,14,9,0,3,2] [] Required := by
  refine splitGap ?_ step178681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169784 : Forces 14 118 15 [1,6,13,0,4,8,10,11,0,9,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step152893 : Forces 14 118 14 [1,6,13,0,4,8,10,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step169781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169783⟩, True.intro⟩, step169784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152894 : Forces 14 118 14 [1,6,0,13,4,8,10,11,0,9,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab51b2d281493894984a4a34618830c2),(2,p 0xd9ab51b29281493894984a4a34518828c2),(2,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step152895 : Forces 14 118 14 [1,6,0,0,4,8,10,11,13,9,0,3,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step152896 : Forces 14 118 14 [1,6,0,0,4,8,10,11,0,9,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step118177 : Forces 14 118 13 [1,6,0,0,4,8,10,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step152892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152893⟩, step152894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152895⟩, True.intro⟩, step152896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71457 : Forces 14 118 12 [1,6,0,0,4,8,10,11,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118177
  decide +kernel

theorem step152897 : Forces 14 118 14 [1,6,0,0,4,8,10,0,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step152898 : Forces 14 118 14 [1,6,13,0,4,8,10,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step152899 : Forces 14 118 14 [1,6,0,13,4,8,10,0,11,9,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a34518828c2),(278,p 0xd9ab50d5a4a948389418420a24418820c2)] ?_
  decide +kernel

theorem step169785 : Forces 14 118 15 [1,6,0,0,4,8,10,13,11,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step169786 : Forces 14 118 15 [1,6,14,0,4,8,10,13,11,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step169787 : Forces 14 118 15 [1,6,0,14,4,8,10,13,11,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step169788 : Forces 14 118 15 [1,6,0,0,4,8,10,13,11,9,14,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step152900 : Forces 14 118 14 [1,6,0,0,4,8,10,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step169785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169786⟩, step169787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152901 : Forces 14 118 14 [1,6,0,0,4,8,10,0,11,9,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step118178 : Forces 14 118 13 [1,6,0,0,4,8,10,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step152897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152898⟩, step152899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152900⟩, True.intro⟩, True.intro⟩, step152901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71458 : Forces 14 118 12 [1,6,0,0,4,8,10,0,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118178
  decide +kernel

theorem step71459 : Forces 14 118 12 [1,6,0,0,4,8,10,0,0,9,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x2a890838d1c318818c2)] ?_
  decide +kernel

theorem step37881 : Forces 14 118 11 [1,6,0,0,4,8,10,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step71454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71455⟩, step71456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71457⟩, step71458⟩, True.intro⟩, step71459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71460 : Forces 14 118 12 [1,6,0,0,4,8,0,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step152902 : Forces 14 118 14 [1,6,11,0,4,8,0,10,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step152903 : Forces 14 118 14 [1,6,11,13,4,8,0,10,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step169789 : Forces 14 118 15 [1,6,11,0,4,8,13,10,0,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step169790 : Forces 14 118 15 [1,6,11,14,4,8,13,10,0,9,0,3,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step169791 : Forces 14 118 15 [1,6,11,0,4,8,13,10,14,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step169792 : Forces 14 118 15 [1,6,11,0,4,8,13,10,0,9,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step152904 : Forces 14 118 14 [1,6,11,0,4,8,13,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step169789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169791⟩, True.intro⟩, step169792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169793 : Forces 14 118 15 [1,6,11,0,4,8,0,10,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169794 : Forces 14 118 15 [1,6,11,14,4,8,0,10,13,9,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step169795 : Forces 14 118 15 [1,6,11,0,4,8,14,10,13,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step169796 : Forces 14 118 15 [1,6,11,0,4,8,0,10,13,9,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step152905 : Forces 14 118 14 [1,6,11,0,4,8,0,10,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step169793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169794⟩, True.intro⟩, True.intro⟩, step169795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152906 : Forces 14 118 14 [1,6,11,0,4,8,0,10,0,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118179 : Forces 14 118 13 [1,6,11,0,4,8,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step152902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152903⟩, True.intro⟩, True.intro⟩, step152904⟩, True.intro⟩, step152905⟩, True.intro⟩, step152906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71461 : Forces 14 118 12 [1,6,11,0,4,8,0,10,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118179
  decide +kernel

theorem step71462 : Forces 14 118 12 [1,6,0,11,4,8,0,10,0,9,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad46cb4a0a92730839441c834618830c2),(454,p 0x366ad46cb4a0a92730839439c834518828c2),(455,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step152907 : Forces 14 118 14 [1,6,0,0,4,8,11,10,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step152908 : Forces 14 118 14 [1,6,13,0,4,8,11,10,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step152909 : Forces 14 118 14 [1,6,0,13,4,8,11,10,0,9,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab51b2d281493894984a4a34618830c2),(2,p 0xd9ab51b29281493894984a4a34518828c2),(2,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step152910 : Forces 14 118 14 [1,6,0,0,4,8,11,10,13,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step152911 : Forces 14 118 14 [1,6,0,0,4,8,11,10,0,9,13,3,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step118180 : Forces 14 118 13 [1,6,0,0,4,8,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step152907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152908⟩, step152909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152910⟩, True.intro⟩, step152911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71463 : Forces 14 118 12 [1,6,0,0,4,8,11,10,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118180
  decide +kernel

theorem step71464 : Forces 14 118 12 [1,6,0,0,4,8,0,10,11,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step71465 : Forces 14 118 12 [1,6,0,0,4,8,0,10,0,9,11,3,2] [] Required := by
  refine priced 10002 [(435,p 0xd9a941524e612728f34618830c2),(869,p 0xa9294111ce60e728d24318818c2),(435,p 0xa9294111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step37882 : Forces 14 118 11 [1,6,0,0,4,8,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step71460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71461⟩, step71462⟩, True.intro⟩, True.intro⟩, step71463⟩, True.intro⟩, step71464⟩, True.intro⟩, step71465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71466 : Forces 14 118 12 [1,6,0,0,4,8,0,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step152912 : Forces 14 118 14 [1,6,11,0,4,8,0,0,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step152913 : Forces 14 118 14 [1,6,11,13,4,8,0,0,10,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step169797 : Forces 14 118 15 [1,6,11,0,4,8,13,0,10,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step169798 : Forces 14 118 15 [1,6,11,14,4,8,13,0,10,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step178684 : Forces 14 118 16 [1,6,11,0,4,8,13,14,10,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178685 : Forces 14 118 16 [1,6,11,15,4,8,13,14,10,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step178686 : Forces 14 118 16 [1,6,11,0,4,8,13,14,10,9,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step169799 : Forces 14 118 15 [1,6,11,0,4,8,13,14,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step178684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169800 : Forces 14 118 15 [1,6,11,0,4,8,13,0,10,9,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step152914 : Forces 14 118 14 [1,6,11,0,4,8,13,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step169797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169799⟩, True.intro⟩, True.intro⟩, step169800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169801 : Forces 14 118 15 [1,6,11,0,4,8,0,13,10,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169802 : Forces 14 118 15 [1,6,11,14,4,8,0,13,10,9,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step178687 : Forces 14 118 16 [1,6,11,0,4,8,14,13,10,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178688 : Forces 14 118 16 [1,6,11,15,4,8,14,13,10,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step178689 : Forces 14 118 16 [1,6,11,0,4,8,14,13,10,9,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step169803 : Forces 14 118 15 [1,6,11,0,4,8,14,13,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step178687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169804 : Forces 14 118 15 [1,6,11,0,4,8,0,13,10,9,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step152915 : Forces 14 118 14 [1,6,11,0,4,8,0,13,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step169801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169802⟩, True.intro⟩, True.intro⟩, step169803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152916 : Forces 14 118 14 [1,6,11,0,4,8,0,0,10,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118181 : Forces 14 118 13 [1,6,11,0,4,8,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step152912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152913⟩, True.intro⟩, True.intro⟩, step152914⟩, step152915⟩, True.intro⟩, True.intro⟩, step152916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71467 : Forces 14 118 12 [1,6,11,0,4,8,0,0,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step118181
  decide +kernel

theorem step71468 : Forces 14 118 12 [1,6,0,11,4,8,0,0,10,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step71469 : Forces 14 118 12 [1,6,0,0,4,8,11,0,10,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step71470 : Forces 14 118 12 [1,6,0,0,4,8,0,11,10,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step71471 : Forces 14 118 12 [1,6,0,0,4,8,0,0,10,9,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x4d11ce60e728d24318818c2)] ?_
  decide +kernel

theorem step37883 : Forces 14 118 11 [1,6,0,0,4,8,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step71466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71467⟩, step71468⟩, True.intro⟩, True.intro⟩, step71469⟩, step71470⟩, True.intro⟩, True.intro⟩, step71471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37884 : Forces 14 118 11 [1,6,0,0,4,8,0,0,0,9,10,3,2] [] Required := by
  refine priced 9998 [(270,p 0x1b55320e610728f34518828c2),(811,p 0x195511ce60e728d24318818c2),(270,p 0x154d11ce60e728d1c318818c2),(811,p 0x154511ce60e728d1c318818c2),(270,p 0x2a88e738b1c318818c2)] ?_
  decide +kernel

theorem step20401 : Forces 14 118 10 [1,6,0,0,4,8,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step37878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37879⟩, step37880⟩, True.intro⟩, True.intro⟩, step37881⟩, step37882⟩, step37883⟩, True.intro⟩, step37884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20402 : Forces 14 118 10 [1,6,0,0,4,8,0,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step20403 : Forces 14 118 10 [1,6,0,0,4,0,8,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
