import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97060 : Forces 13 101 10 [3,1,0,0,0,0,0,6,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step97061 : Forces 13 101 10 [3,1,9,0,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step162648 : Forces 13 101 11 [3,1,0,9,0,0,0,6,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step162649 : Forces 13 101 11 [3,1,10,9,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step248888 : Forces 13 101 12 [3,1,0,9,10,0,0,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step248889 : Forces 13 101 12 [3,1,11,9,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step345959 : Forces 13 101 13 [3,1,0,9,10,11,0,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step345960 : Forces 13 101 13 [3,1,12,9,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431375 : Forces 13 101 15 [3,1,0,9,10,11,12,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431376 : Forces 13 101 15 [3,1,14,9,10,11,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431377 : Forces 13 101 15 [3,1,0,9,10,11,12,6,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step402426 : Forces 13 101 14 [3,1,0,9,10,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step431375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345961 : Forces 13 101 13 [3,1,0,9,10,11,12,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402426
  decide +kernel

theorem step345962 : Forces 13 101 13 [3,1,0,9,10,11,0,6,12,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step248890 : Forces 13 101 12 [3,1,0,9,10,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step345959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345961⟩, True.intro⟩, step345962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345963 : Forces 13 101 13 [3,1,0,9,10,0,11,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345964 : Forces 13 101 13 [3,1,12,9,10,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431378 : Forces 13 101 15 [3,1,0,9,10,12,11,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431379 : Forces 13 101 15 [3,1,14,9,10,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431380 : Forces 13 101 15 [3,1,0,9,10,12,11,6,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step402427 : Forces 13 101 14 [3,1,0,9,10,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step431378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345965 : Forces 13 101 13 [3,1,0,9,10,12,11,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402427
  decide +kernel

theorem step345966 : Forces 13 101 13 [3,1,0,9,10,0,11,6,12,8,5,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step248891 : Forces 13 101 12 [3,1,0,9,10,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step345963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345964⟩, True.intro⟩, True.intro⟩, step345965⟩, True.intro⟩, True.intro⟩, step345966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248892 : Forces 13 101 12 [3,1,0,9,10,0,0,6,11,8,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step162650 : Forces 13 101 11 [3,1,0,9,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step248888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248889⟩, True.intro⟩, True.intro⟩, step248890⟩, step248891⟩, True.intro⟩, step248892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248893 : Forces 13 101 12 [3,1,0,9,0,10,0,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248894 : Forces 13 101 12 [3,1,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step345967 : Forces 13 101 13 [3,1,0,9,11,10,0,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step345968 : Forces 13 101 13 [3,1,12,9,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431381 : Forces 13 101 15 [3,1,0,9,11,10,12,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431382 : Forces 13 101 15 [3,1,14,9,11,10,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431383 : Forces 13 101 15 [3,1,0,9,11,10,12,6,14,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step402428 : Forces 13 101 14 [3,1,0,9,11,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step431381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345969 : Forces 13 101 13 [3,1,0,9,11,10,12,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402428
  decide +kernel

theorem step345970 : Forces 13 101 13 [3,1,0,9,11,10,0,6,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step248895 : Forces 13 101 12 [3,1,0,9,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step345967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345969⟩, True.intro⟩, step345970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345971 : Forces 13 101 13 [3,1,0,9,0,10,11,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step345972 : Forces 13 101 13 [3,1,12,9,0,10,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step345973 : Forces 13 101 13 [3,1,0,9,12,10,11,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step345974 : Forces 13 101 13 [3,1,0,9,0,10,11,6,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step248896 : Forces 13 101 12 [3,1,0,9,0,10,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step345971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345972⟩, True.intro⟩, step345973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248897 : Forces 13 101 12 [3,1,0,9,0,10,0,6,11,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162651 : Forces 13 101 11 [3,1,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step248893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248894⟩, True.intro⟩, step248895⟩, True.intro⟩, step248896⟩, True.intro⟩, step248897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248898 : Forces 13 101 12 [3,1,0,9,0,0,10,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step248899 : Forces 13 101 12 [3,1,11,9,0,0,10,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step345975 : Forces 13 101 13 [3,1,0,9,11,0,10,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345976 : Forces 13 101 13 [3,1,12,9,11,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431384 : Forces 13 101 15 [3,1,0,9,11,12,10,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431385 : Forces 13 101 15 [3,1,14,9,11,12,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431386 : Forces 13 101 15 [3,1,0,9,11,12,10,6,14,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step402429 : Forces 13 101 14 [3,1,0,9,11,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step431384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345977 : Forces 13 101 13 [3,1,0,9,11,12,10,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402429
  decide +kernel

theorem step345978 : Forces 13 101 13 [3,1,0,9,11,0,10,6,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step248900 : Forces 13 101 12 [3,1,0,9,11,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step345975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345976⟩, True.intro⟩, True.intro⟩, step345977⟩, True.intro⟩, True.intro⟩, step345978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345979 : Forces 13 101 13 [3,1,0,9,0,11,10,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step345980 : Forces 13 101 13 [3,1,12,9,0,11,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step345981 : Forces 13 101 13 [3,1,0,9,12,11,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step345982 : Forces 13 101 13 [3,1,0,9,0,11,10,6,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step248901 : Forces 13 101 12 [3,1,0,9,0,11,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step345979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345980⟩, True.intro⟩, step345981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248902 : Forces 13 101 12 [3,1,0,9,0,0,10,6,11,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step162652 : Forces 13 101 11 [3,1,0,9,0,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step248898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248899⟩, True.intro⟩, step248900⟩, step248901⟩, True.intro⟩, True.intro⟩, step248902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162653 : Forces 13 101 11 [3,1,0,9,0,0,0,6,10,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step97062 : Forces 13 101 10 [3,1,0,9,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step162648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162649⟩, True.intro⟩, step162650⟩, step162651⟩, step162652⟩, True.intro⟩, step162653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162654 : Forces 13 101 11 [3,1,0,0,9,0,0,6,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step162655 : Forces 13 101 11 [3,1,10,0,9,0,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c94a089a318a2c420c2104),(3333,p 0x99294113463142108)] ?_
  decide +kernel

theorem step248903 : Forces 13 101 12 [3,1,0,10,9,0,0,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step248904 : Forces 13 101 12 [3,1,11,10,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step345983 : Forces 13 101 13 [3,1,0,10,9,11,0,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step345984 : Forces 13 101 13 [3,1,12,10,9,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431387 : Forces 13 101 15 [3,1,0,10,9,11,12,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431388 : Forces 13 101 15 [3,1,14,10,9,11,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431389 : Forces 13 101 15 [3,1,0,10,9,11,12,6,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step402430 : Forces 13 101 14 [3,1,0,10,9,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step431387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345985 : Forces 13 101 13 [3,1,0,10,9,11,12,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402430
  decide +kernel

theorem step345986 : Forces 13 101 13 [3,1,0,10,9,11,0,6,12,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step248905 : Forces 13 101 12 [3,1,0,10,9,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step345983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345985⟩, True.intro⟩, step345986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345987 : Forces 13 101 13 [3,1,0,10,9,0,11,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345988 : Forces 13 101 13 [3,1,12,10,9,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431390 : Forces 13 101 15 [3,1,0,10,9,12,11,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431391 : Forces 13 101 15 [3,1,14,10,9,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431392 : Forces 13 101 15 [3,1,0,10,9,12,11,6,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step402431 : Forces 13 101 14 [3,1,0,10,9,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step431390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345989 : Forces 13 101 13 [3,1,0,10,9,12,11,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402431
  decide +kernel

theorem step345990 : Forces 13 101 13 [3,1,0,10,9,0,11,6,12,8,5,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step248906 : Forces 13 101 12 [3,1,0,10,9,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step345987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345988⟩, True.intro⟩, True.intro⟩, step345989⟩, True.intro⟩, True.intro⟩, step345990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248907 : Forces 13 101 12 [3,1,0,10,9,0,0,6,11,8,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step162656 : Forces 13 101 11 [3,1,0,10,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step248903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248904⟩, True.intro⟩, True.intro⟩, step248905⟩, step248906⟩, True.intro⟩, step248907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248908 : Forces 13 101 12 [3,1,0,0,9,10,0,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step248909 : Forces 13 101 12 [3,1,11,0,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step345991 : Forces 13 101 13 [3,1,0,11,9,10,0,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step345992 : Forces 13 101 13 [3,1,12,11,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431393 : Forces 13 101 15 [3,1,0,11,9,10,12,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431394 : Forces 13 101 15 [3,1,14,11,9,10,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431395 : Forces 13 101 15 [3,1,0,11,9,10,12,6,14,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step402432 : Forces 13 101 14 [3,1,0,11,9,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step431393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345993 : Forces 13 101 13 [3,1,0,11,9,10,12,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402432
  decide +kernel

theorem step345994 : Forces 13 101 13 [3,1,0,11,9,10,0,6,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step248910 : Forces 13 101 12 [3,1,0,11,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step345991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345993⟩, True.intro⟩, step345994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345995 : Forces 13 101 13 [3,1,0,0,9,10,11,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step345996 : Forces 13 101 13 [3,1,12,0,9,10,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step345997 : Forces 13 101 13 [3,1,0,12,9,10,11,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step345998 : Forces 13 101 13 [3,1,0,0,9,10,11,6,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step248911 : Forces 13 101 12 [3,1,0,0,9,10,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step345995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345996⟩, step345997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248912 : Forces 13 101 12 [3,1,0,0,9,10,0,6,11,8,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step162657 : Forces 13 101 11 [3,1,0,0,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step248908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248909⟩, step248910⟩, True.intro⟩, True.intro⟩, step248911⟩, True.intro⟩, step248912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248913 : Forces 13 101 12 [3,1,0,0,9,0,10,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step248914 : Forces 13 101 12 [3,1,11,0,9,0,10,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step345999 : Forces 13 101 13 [3,1,0,11,9,0,10,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step346000 : Forces 13 101 13 [3,1,12,11,9,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431396 : Forces 13 101 15 [3,1,0,11,9,12,10,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431397 : Forces 13 101 15 [3,1,14,11,9,12,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431398 : Forces 13 101 15 [3,1,0,11,9,12,10,6,14,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step402433 : Forces 13 101 14 [3,1,0,11,9,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step431396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346001 : Forces 13 101 13 [3,1,0,11,9,12,10,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402433
  decide +kernel

theorem step346002 : Forces 13 101 13 [3,1,0,11,9,0,10,6,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step248915 : Forces 13 101 12 [3,1,0,11,9,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step345999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346000⟩, True.intro⟩, True.intro⟩, step346001⟩, True.intro⟩, True.intro⟩, step346002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346003 : Forces 13 101 13 [3,1,0,0,9,11,10,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step346004 : Forces 13 101 13 [3,1,12,0,9,11,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step346005 : Forces 13 101 13 [3,1,0,12,9,11,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step346006 : Forces 13 101 13 [3,1,0,0,9,11,10,6,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step248916 : Forces 13 101 12 [3,1,0,0,9,11,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step346003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346004⟩, step346005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248917 : Forces 13 101 12 [3,1,0,0,9,0,10,6,11,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step162658 : Forces 13 101 11 [3,1,0,0,9,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step248913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248914⟩, step248915⟩, True.intro⟩, step248916⟩, True.intro⟩, True.intro⟩, step248917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162659 : Forces 13 101 11 [3,1,0,0,9,0,0,6,10,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step97063 : Forces 13 101 10 [3,1,0,0,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step162654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162655⟩, step162656⟩, True.intro⟩, step162657⟩, step162658⟩, True.intro⟩, step162659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162660 : Forces 13 101 11 [3,1,0,0,0,9,0,6,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step162661 : Forces 13 101 11 [3,1,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xa92941120e61a58841842082102),(1,p 0x264a5020e71a2108),(1,p 0x264a501ce71a2108),(3,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step248918 : Forces 13 101 12 [3,1,0,10,0,9,0,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248919 : Forces 13 101 12 [3,1,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step346007 : Forces 13 101 13 [3,1,0,10,11,9,0,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step346008 : Forces 13 101 13 [3,1,12,10,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step346009 : Forces 13 101 13 [3,1,0,10,11,9,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step346010 : Forces 13 101 13 [3,1,0,10,11,9,0,6,12,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step248920 : Forces 13 101 12 [3,1,0,10,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step346007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346009⟩, True.intro⟩, step346010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346011 : Forces 13 101 13 [3,1,0,10,0,9,11,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346012 : Forces 13 101 13 [3,1,12,10,0,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431399 : Forces 13 101 15 [3,1,0,10,12,9,11,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431400 : Forces 13 101 15 [3,1,14,10,12,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431401 : Forces 13 101 15 [3,1,0,10,12,9,11,6,14,8,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step402434 : Forces 13 101 14 [3,1,0,10,12,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step431399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346013 : Forces 13 101 13 [3,1,0,10,12,9,11,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402434
  decide +kernel

theorem step346014 : Forces 13 101 13 [3,1,0,10,0,9,11,6,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step248921 : Forces 13 101 12 [3,1,0,10,0,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step346011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346012⟩, True.intro⟩, step346013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248922 : Forces 13 101 12 [3,1,0,10,0,9,0,6,11,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162662 : Forces 13 101 11 [3,1,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step248918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248919⟩, True.intro⟩, step248920⟩, True.intro⟩, step248921⟩, True.intro⟩, step248922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248923 : Forces 13 101 12 [3,1,0,0,10,9,0,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step248924 : Forces 13 101 12 [3,1,11,0,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step346015 : Forces 13 101 13 [3,1,0,11,10,9,0,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step346016 : Forces 13 101 13 [3,1,12,11,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step346017 : Forces 13 101 13 [3,1,0,11,10,9,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step346018 : Forces 13 101 13 [3,1,0,11,10,9,0,6,12,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step248925 : Forces 13 101 12 [3,1,0,11,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step346015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346017⟩, True.intro⟩, step346018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346019 : Forces 13 101 13 [3,1,0,0,10,9,11,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step346020 : Forces 13 101 13 [3,1,12,0,10,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431402 : Forces 13 101 15 [3,1,0,12,10,9,11,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431403 : Forces 13 101 15 [3,1,14,12,10,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431404 : Forces 13 101 15 [3,1,0,12,10,9,11,6,14,8,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step402435 : Forces 13 101 14 [3,1,0,12,10,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step431402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346021 : Forces 13 101 13 [3,1,0,12,10,9,11,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402435
  decide +kernel

theorem step346022 : Forces 13 101 13 [3,1,0,0,10,9,11,6,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step248926 : Forces 13 101 12 [3,1,0,0,10,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step346019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346020⟩, step346021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248927 : Forces 13 101 12 [3,1,0,0,10,9,0,6,11,8,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step162663 : Forces 13 101 11 [3,1,0,0,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step248923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248924⟩, step248925⟩, True.intro⟩, True.intro⟩, step248926⟩, True.intro⟩, step248927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248928 : Forces 13 101 12 [3,1,0,0,0,9,10,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step248929 : Forces 13 101 12 [3,1,11,0,0,9,10,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step346023 : Forces 13 101 13 [3,1,0,11,0,9,10,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346024 : Forces 13 101 13 [3,1,12,11,0,9,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431405 : Forces 13 101 15 [3,1,0,11,12,9,10,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431406 : Forces 13 101 15 [3,1,14,11,12,9,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450491 : Forces 13 101 18 [3,1,0,11,12,9,10,6,14,8,5,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450492 : Forces 13 101 18 [3,1,17,11,12,9,10,6,14,8,5,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step449110 : Forces 13 101 17 [3,1,0,11,12,9,10,6,14,8,5,2] [] Required := by
  refine splitGap ?_ step450491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444164 : Forces 13 101 16 [3,1,0,11,12,9,10,6,14,8,5,2] [] Required := by
  refine advance 6 8 ?_ step449110
  decide +kernel

theorem step431407 : Forces 13 101 15 [3,1,0,11,12,9,10,6,14,8,5,2] [] Required := by
  refine advance 9 12 ?_ step444164
  decide +kernel

theorem step402436 : Forces 13 101 14 [3,1,0,11,12,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step431405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346025 : Forces 13 101 13 [3,1,0,11,12,9,10,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402436
  decide +kernel

theorem step346026 : Forces 13 101 13 [3,1,0,11,0,9,10,6,12,8,5,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step248930 : Forces 13 101 12 [3,1,0,11,0,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step346023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346024⟩, True.intro⟩, step346025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346027 : Forces 13 101 13 [3,1,0,0,11,9,10,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step346028 : Forces 13 101 13 [3,1,12,0,11,9,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431408 : Forces 13 101 15 [3,1,0,12,11,9,10,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431409 : Forces 13 101 15 [3,1,14,12,11,9,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431410 : Forces 13 101 15 [3,1,0,12,11,9,10,6,14,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step402437 : Forces 13 101 14 [3,1,0,12,11,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step431408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346029 : Forces 13 101 13 [3,1,0,12,11,9,10,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402437
  decide +kernel

theorem step346030 : Forces 13 101 13 [3,1,0,0,11,9,10,6,12,8,5,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step248931 : Forces 13 101 12 [3,1,0,0,11,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step346027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346028⟩, step346029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248932 : Forces 13 101 12 [3,1,0,0,0,9,10,6,11,8,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step162664 : Forces 13 101 11 [3,1,0,0,0,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step248928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248929⟩, step248930⟩, step248931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162665 : Forces 13 101 11 [3,1,0,0,0,9,0,6,10,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97064 : Forces 13 101 10 [3,1,0,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step162660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162661⟩, step162662⟩, step162663⟩, True.intro⟩, step162664⟩, True.intro⟩, step162665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97065 : Forces 13 101 10 [3,1,0,0,0,0,9,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step97066 : Forces 13 101 10 [3,1,0,0,0,0,0,6,9,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step47230 : Forces 13 101 9 [3,1,0,0,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step97060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97061⟩, step97062⟩, step97063⟩, step97064⟩, step97065⟩, True.intro⟩, step97066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47231 : Forces 13 101 9 [3,1,0,0,0,0,0,0,6,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step47232 : Forces 13 101 9 [3,1,8,0,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x64c524aa679e68a41852082902),(1,p 0x64c5249a679a58841842082102),(2,p 0x64b5249a679a58841842082102),(1,p 0x64b5249a279a58841842082102),(1,p 0x325a924d13cd2c420c2104),(10,p 0x2279a294a)] ?_
  decide +kernel

end Pure13L101
