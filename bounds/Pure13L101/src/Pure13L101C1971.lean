import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96191 : Forces 13 101 10 [3,1,0,0,0,0,0,5,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step96192 : Forces 13 101 10 [3,1,9,0,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step160999 : Forces 13 101 11 [3,1,0,9,0,0,0,5,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step161000 : Forces 13 101 11 [3,1,10,9,0,0,0,5,0,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step245773 : Forces 13 101 12 [3,1,0,9,10,0,0,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step245774 : Forces 13 101 12 [3,1,11,9,10,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step341778 : Forces 13 101 13 [3,1,0,9,10,11,0,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341779 : Forces 13 101 13 [3,1,12,9,10,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430698 : Forces 13 101 15 [3,1,0,9,10,11,12,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430699 : Forces 13 101 15 [3,1,14,9,10,11,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430700 : Forces 13 101 15 [3,1,0,9,10,11,12,5,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step400301 : Forces 13 101 14 [3,1,0,9,10,11,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step430698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341780 : Forces 13 101 13 [3,1,0,9,10,11,12,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step400301
  decide +kernel

theorem step341781 : Forces 13 101 13 [3,1,0,9,10,11,0,5,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step245775 : Forces 13 101 12 [3,1,0,9,10,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341780⟩, True.intro⟩, step341781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341782 : Forces 13 101 13 [3,1,0,9,10,0,11,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341783 : Forces 13 101 13 [3,1,12,9,10,0,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430701 : Forces 13 101 15 [3,1,0,9,10,12,11,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430702 : Forces 13 101 15 [3,1,14,9,10,12,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430703 : Forces 13 101 15 [3,1,0,9,10,12,11,5,14,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step400302 : Forces 13 101 14 [3,1,0,9,10,12,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step430701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341784 : Forces 13 101 13 [3,1,0,9,10,12,11,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step400302
  decide +kernel

theorem step341785 : Forces 13 101 13 [3,1,0,9,10,0,11,5,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step245776 : Forces 13 101 12 [3,1,0,9,10,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341783⟩, True.intro⟩, True.intro⟩, step341784⟩, True.intro⟩, True.intro⟩, step341785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245777 : Forces 13 101 12 [3,1,0,9,10,0,0,5,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step161001 : Forces 13 101 11 [3,1,0,9,10,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step245773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245774⟩, True.intro⟩, True.intro⟩, step245775⟩, step245776⟩, True.intro⟩, step245777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245778 : Forces 13 101 12 [3,1,0,9,0,10,0,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245779 : Forces 13 101 12 [3,1,11,9,0,10,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step341786 : Forces 13 101 13 [3,1,0,9,11,10,0,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341787 : Forces 13 101 13 [3,1,12,9,11,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430704 : Forces 13 101 15 [3,1,0,9,11,10,12,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430705 : Forces 13 101 15 [3,1,14,9,11,10,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430706 : Forces 13 101 15 [3,1,0,9,11,10,12,5,14,7,6,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step400303 : Forces 13 101 14 [3,1,0,9,11,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step430704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341788 : Forces 13 101 13 [3,1,0,9,11,10,12,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step400303
  decide +kernel

theorem step341789 : Forces 13 101 13 [3,1,0,9,11,10,0,5,12,7,6,2] [] Required := by
  refine collision 3 6 7 11 30 ?_
  decide +kernel

theorem step245780 : Forces 13 101 12 [3,1,0,9,11,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341788⟩, True.intro⟩, step341789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341790 : Forces 13 101 13 [3,1,0,9,0,10,11,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341791 : Forces 13 101 13 [3,1,12,9,0,10,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step341792 : Forces 13 101 13 [3,1,0,9,12,10,11,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step341793 : Forces 13 101 13 [3,1,0,9,0,10,11,5,12,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step245781 : Forces 13 101 12 [3,1,0,9,0,10,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341791⟩, True.intro⟩, step341792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245782 : Forces 13 101 12 [3,1,0,9,0,10,0,5,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161002 : Forces 13 101 11 [3,1,0,9,0,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step245778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245779⟩, True.intro⟩, step245780⟩, True.intro⟩, step245781⟩, True.intro⟩, step245782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161003 : Forces 13 101 11 [3,1,0,9,0,0,10,5,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step161004 : Forces 13 101 11 [3,1,0,9,0,0,0,5,10,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step96193 : Forces 13 101 10 [3,1,0,9,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step160999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161000⟩, True.intro⟩, step161001⟩, step161002⟩, step161003⟩, True.intro⟩, step161004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161005 : Forces 13 101 11 [3,1,0,0,9,0,0,5,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step161006 : Forces 13 101 11 [3,1,10,0,9,0,0,5,0,7,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c94a089a318a2c420c2104),(3333,p 0x99294113463142108)] ?_
  decide +kernel

theorem step245783 : Forces 13 101 12 [3,1,0,10,9,0,0,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step245784 : Forces 13 101 12 [3,1,11,10,9,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step341794 : Forces 13 101 13 [3,1,0,10,9,11,0,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341795 : Forces 13 101 13 [3,1,12,10,9,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430707 : Forces 13 101 15 [3,1,0,10,9,11,12,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430708 : Forces 13 101 15 [3,1,14,10,9,11,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430709 : Forces 13 101 15 [3,1,0,10,9,11,12,5,14,7,6,2] [] Required := by
  refine collision 4 7 7 11 32 ?_
  decide +kernel

theorem step400304 : Forces 13 101 14 [3,1,0,10,9,11,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step430707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341796 : Forces 13 101 13 [3,1,0,10,9,11,12,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step400304
  decide +kernel

theorem step341797 : Forces 13 101 13 [3,1,0,10,9,11,0,5,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step245785 : Forces 13 101 12 [3,1,0,10,9,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341796⟩, True.intro⟩, step341797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341798 : Forces 13 101 13 [3,1,0,10,9,0,11,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341799 : Forces 13 101 13 [3,1,12,10,9,0,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430710 : Forces 13 101 15 [3,1,0,10,9,12,11,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430711 : Forces 13 101 15 [3,1,14,10,9,12,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430712 : Forces 13 101 15 [3,1,0,10,9,12,11,5,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step400305 : Forces 13 101 14 [3,1,0,10,9,12,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step430710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341800 : Forces 13 101 13 [3,1,0,10,9,12,11,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step400305
  decide +kernel

theorem step341801 : Forces 13 101 13 [3,1,0,10,9,0,11,5,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step245786 : Forces 13 101 12 [3,1,0,10,9,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341799⟩, True.intro⟩, True.intro⟩, step341800⟩, True.intro⟩, True.intro⟩, step341801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245787 : Forces 13 101 12 [3,1,0,10,9,0,0,5,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step161007 : Forces 13 101 11 [3,1,0,10,9,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step245783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245784⟩, True.intro⟩, True.intro⟩, step245785⟩, step245786⟩, True.intro⟩, step245787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245788 : Forces 13 101 12 [3,1,0,0,9,10,0,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step245789 : Forces 13 101 12 [3,1,11,0,9,10,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step341802 : Forces 13 101 13 [3,1,0,11,9,10,0,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341803 : Forces 13 101 13 [3,1,12,11,9,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430713 : Forces 13 101 15 [3,1,0,11,9,10,12,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430714 : Forces 13 101 15 [3,1,14,11,9,10,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430715 : Forces 13 101 15 [3,1,0,11,9,10,12,5,14,7,6,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step400306 : Forces 13 101 14 [3,1,0,11,9,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step430713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341804 : Forces 13 101 13 [3,1,0,11,9,10,12,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step400306
  decide +kernel

theorem step341805 : Forces 13 101 13 [3,1,0,11,9,10,0,5,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step245790 : Forces 13 101 12 [3,1,0,11,9,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341804⟩, True.intro⟩, step341805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341806 : Forces 13 101 13 [3,1,0,0,9,10,11,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step341807 : Forces 13 101 13 [3,1,12,0,9,10,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step341808 : Forces 13 101 13 [3,1,0,12,9,10,11,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step341809 : Forces 13 101 13 [3,1,0,0,9,10,11,5,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step245791 : Forces 13 101 12 [3,1,0,0,9,10,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341807⟩, step341808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245792 : Forces 13 101 12 [3,1,0,0,9,10,0,5,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step161008 : Forces 13 101 11 [3,1,0,0,9,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step245788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245789⟩, step245790⟩, True.intro⟩, True.intro⟩, step245791⟩, True.intro⟩, step245792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161009 : Forces 13 101 11 [3,1,0,0,9,0,10,5,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step161010 : Forces 13 101 11 [3,1,0,0,9,0,0,5,10,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step96194 : Forces 13 101 10 [3,1,0,0,9,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step161005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161006⟩, step161007⟩, True.intro⟩, step161008⟩, step161009⟩, True.intro⟩, step161010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161011 : Forces 13 101 11 [3,1,0,0,0,9,0,5,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step161012 : Forces 13 101 11 [3,1,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0xa92941120e61a58841842082102),(1,p 0x264a5020e71a2108),(1,p 0x264a501ce71a2108),(3,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step245793 : Forces 13 101 12 [3,1,0,10,0,9,0,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245794 : Forces 13 101 12 [3,1,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step341810 : Forces 13 101 13 [3,1,0,10,11,9,0,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341811 : Forces 13 101 13 [3,1,12,10,11,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step341812 : Forces 13 101 13 [3,1,0,10,11,9,12,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step341813 : Forces 13 101 13 [3,1,0,10,11,9,0,5,12,7,6,2] [] Required := by
  refine collision 3 6 7 11 30 ?_
  decide +kernel

theorem step245795 : Forces 13 101 12 [3,1,0,10,11,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341812⟩, True.intro⟩, step341813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341814 : Forces 13 101 13 [3,1,0,10,0,9,11,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341815 : Forces 13 101 13 [3,1,12,10,0,9,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430716 : Forces 13 101 15 [3,1,0,10,12,9,11,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430717 : Forces 13 101 15 [3,1,14,10,12,9,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430718 : Forces 13 101 15 [3,1,0,10,12,9,11,5,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step400307 : Forces 13 101 14 [3,1,0,10,12,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step430716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341816 : Forces 13 101 13 [3,1,0,10,12,9,11,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step400307
  decide +kernel

theorem step341817 : Forces 13 101 13 [3,1,0,10,0,9,11,5,12,7,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step245796 : Forces 13 101 12 [3,1,0,10,0,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341815⟩, True.intro⟩, step341816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245797 : Forces 13 101 12 [3,1,0,10,0,9,0,5,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161013 : Forces 13 101 11 [3,1,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step245793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245794⟩, True.intro⟩, step245795⟩, True.intro⟩, step245796⟩, True.intro⟩, step245797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245798 : Forces 13 101 12 [3,1,0,0,10,9,0,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step245799 : Forces 13 101 12 [3,1,11,0,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step341818 : Forces 13 101 13 [3,1,0,11,10,9,0,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341819 : Forces 13 101 13 [3,1,12,11,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step341820 : Forces 13 101 13 [3,1,0,11,10,9,12,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step341821 : Forces 13 101 13 [3,1,0,11,10,9,0,5,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step245800 : Forces 13 101 12 [3,1,0,11,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341820⟩, True.intro⟩, step341821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341822 : Forces 13 101 13 [3,1,0,0,10,9,11,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step341823 : Forces 13 101 13 [3,1,12,0,10,9,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430719 : Forces 13 101 15 [3,1,0,12,10,9,11,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430720 : Forces 13 101 15 [3,1,14,12,10,9,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430721 : Forces 13 101 15 [3,1,0,12,10,9,11,5,14,7,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step400308 : Forces 13 101 14 [3,1,0,12,10,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step430719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341824 : Forces 13 101 13 [3,1,0,12,10,9,11,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step400308
  decide +kernel

theorem step341825 : Forces 13 101 13 [3,1,0,0,10,9,11,5,12,7,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step245801 : Forces 13 101 12 [3,1,0,0,10,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341823⟩, step341824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245802 : Forces 13 101 12 [3,1,0,0,10,9,0,5,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step161014 : Forces 13 101 11 [3,1,0,0,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step245798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245799⟩, step245800⟩, True.intro⟩, True.intro⟩, step245801⟩, True.intro⟩, step245802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161015 : Forces 13 101 11 [3,1,0,0,0,9,10,5,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step161016 : Forces 13 101 11 [3,1,0,0,0,9,0,5,10,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step96195 : Forces 13 101 10 [3,1,0,0,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step161011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161012⟩, step161013⟩, step161014⟩, True.intro⟩, step161015⟩, True.intro⟩, step161016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161017 : Forces 13 101 11 [3,1,0,0,0,0,9,5,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step161018 : Forces 13 101 11 [3,1,10,0,0,0,9,5,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step245803 : Forces 13 101 12 [3,1,0,10,0,0,9,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step245804 : Forces 13 101 12 [3,1,11,10,0,0,9,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step341826 : Forces 13 101 13 [3,1,0,10,11,0,9,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341827 : Forces 13 101 13 [3,1,12,10,11,0,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step341828 : Forces 13 101 13 [3,1,0,10,11,12,9,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step341829 : Forces 13 101 13 [3,1,0,10,11,0,9,5,12,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step245805 : Forces 13 101 12 [3,1,0,10,11,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341827⟩, True.intro⟩, True.intro⟩, step341828⟩, True.intro⟩, True.intro⟩, step341829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341830 : Forces 13 101 13 [3,1,0,10,0,11,9,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341831 : Forces 13 101 13 [3,1,12,10,0,11,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449054 : Forces 13 101 17 [3,1,0,10,12,11,9,5,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449055 : Forces 13 101 17 [3,1,16,10,12,11,9,5,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step449056 : Forces 13 101 17 [3,1,0,10,12,11,9,5,16,7,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step443814 : Forces 13 101 16 [3,1,0,10,12,11,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step449054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430722 : Forces 13 101 15 [3,1,0,10,12,11,9,5,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443814
  decide +kernel

theorem step400309 : Forces 13 101 14 [3,1,0,10,12,11,9,5,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step430722
  decide +kernel

theorem step341832 : Forces 13 101 13 [3,1,0,10,12,11,9,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step400309
  decide +kernel

theorem step341833 : Forces 13 101 13 [3,1,0,10,0,11,9,5,12,7,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step245806 : Forces 13 101 12 [3,1,0,10,0,11,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341831⟩, True.intro⟩, step341832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245807 : Forces 13 101 12 [3,1,0,10,0,0,9,5,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step161019 : Forces 13 101 11 [3,1,0,10,0,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step245803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245804⟩, True.intro⟩, step245805⟩, step245806⟩, True.intro⟩, True.intro⟩, step245807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245808 : Forces 13 101 12 [3,1,0,0,10,0,9,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step245809 : Forces 13 101 12 [3,1,11,0,10,0,9,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step341834 : Forces 13 101 13 [3,1,0,11,10,0,9,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341835 : Forces 13 101 13 [3,1,12,11,10,0,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step341836 : Forces 13 101 13 [3,1,0,11,10,12,9,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step341837 : Forces 13 101 13 [3,1,0,11,10,0,9,5,12,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step245810 : Forces 13 101 12 [3,1,0,11,10,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341835⟩, True.intro⟩, True.intro⟩, step341836⟩, True.intro⟩, True.intro⟩, step341837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341838 : Forces 13 101 13 [3,1,0,0,10,11,9,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step341839 : Forces 13 101 13 [3,1,12,0,10,11,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449057 : Forces 13 101 17 [3,1,0,12,10,11,9,5,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449058 : Forces 13 101 17 [3,1,16,12,10,11,9,5,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step449059 : Forces 13 101 17 [3,1,0,12,10,11,9,5,16,7,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step443815 : Forces 13 101 16 [3,1,0,12,10,11,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step449057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430723 : Forces 13 101 15 [3,1,0,12,10,11,9,5,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443815
  decide +kernel

theorem step400310 : Forces 13 101 14 [3,1,0,12,10,11,9,5,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step430723
  decide +kernel

theorem step341840 : Forces 13 101 13 [3,1,0,12,10,11,9,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step400310
  decide +kernel

theorem step341841 : Forces 13 101 13 [3,1,0,0,10,11,9,5,12,7,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step245811 : Forces 13 101 12 [3,1,0,0,10,11,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341839⟩, step341840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245812 : Forces 13 101 12 [3,1,0,0,10,0,9,5,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step161020 : Forces 13 101 11 [3,1,0,0,10,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step245808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245809⟩, step245810⟩, True.intro⟩, step245811⟩, True.intro⟩, True.intro⟩, step245812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245813 : Forces 13 101 12 [3,1,0,0,0,10,9,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step245814 : Forces 13 101 12 [3,1,11,0,0,10,9,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step341842 : Forces 13 101 13 [3,1,0,11,0,10,9,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341843 : Forces 13 101 13 [3,1,12,11,0,10,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449060 : Forces 13 101 17 [3,1,0,11,12,10,9,5,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449061 : Forces 13 101 17 [3,1,16,11,12,10,9,5,0,7,6,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step449062 : Forces 13 101 17 [3,1,0,11,12,10,9,5,16,7,6,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step443816 : Forces 13 101 16 [3,1,0,11,12,10,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step449060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430724 : Forces 13 101 15 [3,1,0,11,12,10,9,5,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443816
  decide +kernel

theorem step400311 : Forces 13 101 14 [3,1,0,11,12,10,9,5,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step430724
  decide +kernel

theorem step341844 : Forces 13 101 13 [3,1,0,11,12,10,9,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step400311
  decide +kernel

theorem step341845 : Forces 13 101 13 [3,1,0,11,0,10,9,5,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step245815 : Forces 13 101 12 [3,1,0,11,0,10,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341843⟩, True.intro⟩, step341844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341846 : Forces 13 101 13 [3,1,0,0,11,10,9,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step341847 : Forces 13 101 13 [3,1,12,0,11,10,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449063 : Forces 13 101 17 [3,1,0,12,11,10,9,5,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450872 : Forces 13 101 19 [3,1,16,12,11,10,9,5,0,7,6,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450873 : Forces 13 101 19 [3,1,16,12,11,10,9,5,18,7,6,2] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step450467 : Forces 13 101 18 [3,1,16,12,11,10,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step450872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449064 : Forces 13 101 17 [3,1,16,12,11,10,9,5,0,7,6,2] [] Required := by
  refine advance 1 3 ?_ step450467
  decide +kernel

theorem step449065 : Forces 13 101 17 [3,1,0,12,11,10,9,5,16,7,6,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step443817 : Forces 13 101 16 [3,1,0,12,11,10,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step449063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430725 : Forces 13 101 15 [3,1,0,12,11,10,9,5,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443817
  decide +kernel

theorem step400312 : Forces 13 101 14 [3,1,0,12,11,10,9,5,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step430725
  decide +kernel

theorem step341848 : Forces 13 101 13 [3,1,0,12,11,10,9,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step400312
  decide +kernel

theorem step341849 : Forces 13 101 13 [3,1,0,0,11,10,9,5,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step245816 : Forces 13 101 12 [3,1,0,0,11,10,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step341846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341847⟩, step341848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245817 : Forces 13 101 12 [3,1,0,0,0,10,9,5,11,7,6,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step161021 : Forces 13 101 11 [3,1,0,0,0,10,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step245813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245814⟩, step245815⟩, step245816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161022 : Forces 13 101 11 [3,1,0,0,0,0,9,5,10,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step96196 : Forces 13 101 10 [3,1,0,0,0,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step161017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161018⟩, step161019⟩, step161020⟩, step161021⟩, True.intro⟩, True.intro⟩, step161022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96197 : Forces 13 101 10 [3,1,0,0,0,0,0,5,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step46868 : Forces 13 101 9 [3,1,0,0,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96192⟩, step96193⟩, step96194⟩, step96195⟩, step96196⟩, True.intro⟩, step96197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20458 : Forces 13 101 8 [3,1,0,0,0,0,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step46868
  decide +kernel

theorem step9193 : Forces 13 101 7 [3,1,0,0,0,0,0,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f2c518828c2),(1,p 0x32c98a4934d13cd24418820c2),(1,p 0xc98a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step9194 : Forces 13 101 7 [3,1,6,0,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(625,p 0x1964c524aa699e68a41852082902),(208,p 0x1964c524aa699e68a41852082102),(417,p 0x1964c524aa689e58841842082102),(208,p 0x64a52899e79a2108),(209,p 0x64a52899e69a2108),(208,p 0x64a52889e69a2108),(625,p 0x19294a2279a294a)] ?_
  decide +kernel

end Pure13L101
