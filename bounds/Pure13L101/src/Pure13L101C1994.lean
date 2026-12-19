import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47182 : Forces 13 101 9 [3,1,0,0,0,0,0,6,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step47183 : Forces 13 101 9 [3,1,8,0,0,0,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step161862 : Forces 13 101 11 [3,1,0,8,0,0,0,6,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step161863 : Forces 13 101 11 [3,1,10,8,0,0,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step246839 : Forces 13 101 12 [3,1,0,8,10,0,0,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step246840 : Forces 13 101 12 [3,1,11,8,10,0,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400935 : Forces 13 101 14 [3,1,0,8,10,11,0,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400936 : Forces 13 101 14 [3,1,13,8,10,11,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443980 : Forces 13 101 16 [3,1,0,8,10,11,13,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443981 : Forces 13 101 16 [3,1,15,8,10,11,13,6,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step443982 : Forces 13 101 16 [3,1,0,8,10,11,13,6,15,5,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step430962 : Forces 13 101 15 [3,1,0,8,10,11,13,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step443980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400937 : Forces 13 101 14 [3,1,0,8,10,11,13,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430962
  decide +kernel

theorem step400938 : Forces 13 101 14 [3,1,0,8,10,11,0,6,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step342974 : Forces 13 101 13 [3,1,0,8,10,11,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400937⟩, True.intro⟩, step400938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246841 : Forces 13 101 12 [3,1,0,8,10,11,0,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342974
  decide +kernel

theorem step400939 : Forces 13 101 14 [3,1,0,8,10,0,11,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400940 : Forces 13 101 14 [3,1,13,8,10,0,11,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443983 : Forces 13 101 16 [3,1,0,8,10,13,11,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443984 : Forces 13 101 16 [3,1,15,8,10,13,11,6,0,5,7,2] [] Required := by
  refine collision 1 4 5 7 24 ?_
  decide +kernel

theorem step449079 : Forces 13 101 17 [3,1,0,8,10,13,11,6,15,5,7,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449080 : Forces 13 101 17 [3,1,16,8,10,13,11,6,15,5,7,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step443985 : Forces 13 101 16 [3,1,0,8,10,13,11,6,15,5,7,2] [] Required := by
  refine splitGap ?_ step449079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430963 : Forces 13 101 15 [3,1,0,8,10,13,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step443983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400941 : Forces 13 101 14 [3,1,0,8,10,13,11,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430963
  decide +kernel

theorem step400942 : Forces 13 101 14 [3,1,0,8,10,0,11,6,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step342975 : Forces 13 101 13 [3,1,0,8,10,0,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400940⟩, True.intro⟩, True.intro⟩, step400941⟩, True.intro⟩, True.intro⟩, step400942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246842 : Forces 13 101 12 [3,1,0,8,10,0,11,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342975
  decide +kernel

theorem step246843 : Forces 13 101 12 [3,1,0,8,10,0,0,6,11,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step161864 : Forces 13 101 11 [3,1,0,8,10,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step246839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246840⟩, True.intro⟩, True.intro⟩, step246841⟩, step246842⟩, True.intro⟩, step246843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246844 : Forces 13 101 12 [3,1,0,8,0,10,0,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246845 : Forces 13 101 12 [3,1,11,8,0,10,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400943 : Forces 13 101 14 [3,1,0,8,11,10,0,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400944 : Forces 13 101 14 [3,1,13,8,11,10,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400945 : Forces 13 101 14 [3,1,0,8,11,10,13,6,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step400946 : Forces 13 101 14 [3,1,0,8,11,10,0,6,13,5,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step342976 : Forces 13 101 13 [3,1,0,8,11,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400945⟩, True.intro⟩, step400946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246846 : Forces 13 101 12 [3,1,0,8,11,10,0,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342976
  decide +kernel

theorem step400947 : Forces 13 101 14 [3,1,0,8,0,10,11,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400948 : Forces 13 101 14 [3,1,13,8,0,10,11,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400949 : Forces 13 101 14 [3,1,0,8,13,10,11,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step400950 : Forces 13 101 14 [3,1,0,8,0,10,11,6,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step342977 : Forces 13 101 13 [3,1,0,8,0,10,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400948⟩, True.intro⟩, step400949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246847 : Forces 13 101 12 [3,1,0,8,0,10,11,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342977
  decide +kernel

theorem step246848 : Forces 13 101 12 [3,1,0,8,0,10,0,6,11,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161865 : Forces 13 101 11 [3,1,0,8,0,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step246844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246845⟩, True.intro⟩, step246846⟩, True.intro⟩, step246847⟩, True.intro⟩, step246848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246849 : Forces 13 101 12 [3,1,0,8,0,0,10,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step246850 : Forces 13 101 12 [3,1,11,8,0,0,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400951 : Forces 13 101 14 [3,1,0,8,11,0,10,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400952 : Forces 13 101 14 [3,1,13,8,11,0,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443986 : Forces 13 101 16 [3,1,0,8,11,13,10,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443987 : Forces 13 101 16 [3,1,15,8,11,13,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step443988 : Forces 13 101 16 [3,1,0,8,11,13,10,6,15,5,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step430964 : Forces 13 101 15 [3,1,0,8,11,13,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step443986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400953 : Forces 13 101 14 [3,1,0,8,11,13,10,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430964
  decide +kernel

theorem step400954 : Forces 13 101 14 [3,1,0,8,11,0,10,6,13,5,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step342978 : Forces 13 101 13 [3,1,0,8,11,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400952⟩, True.intro⟩, True.intro⟩, step400953⟩, True.intro⟩, True.intro⟩, step400954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246851 : Forces 13 101 12 [3,1,0,8,11,0,10,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342978
  decide +kernel

theorem step400955 : Forces 13 101 14 [3,1,0,8,0,11,10,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400956 : Forces 13 101 14 [3,1,13,8,0,11,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400957 : Forces 13 101 14 [3,1,0,8,13,11,10,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step400958 : Forces 13 101 14 [3,1,0,8,0,11,10,6,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step342979 : Forces 13 101 13 [3,1,0,8,0,11,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400956⟩, True.intro⟩, step400957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246852 : Forces 13 101 12 [3,1,0,8,0,11,10,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342979
  decide +kernel

theorem step246853 : Forces 13 101 12 [3,1,0,8,0,0,10,6,11,5,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161866 : Forces 13 101 11 [3,1,0,8,0,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step246849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246850⟩, True.intro⟩, step246851⟩, step246852⟩, True.intro⟩, True.intro⟩, step246853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161867 : Forces 13 101 11 [3,1,0,8,0,0,0,6,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step96840 : Forces 13 101 10 [3,1,0,8,0,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step161862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161863⟩, True.intro⟩, step161864⟩, step161865⟩, step161866⟩, True.intro⟩, step161867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47184 : Forces 13 101 9 [3,1,0,8,0,0,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step96840
  decide +kernel

theorem step161868 : Forces 13 101 11 [3,1,0,0,8,0,0,6,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step161869 : Forces 13 101 11 [3,1,10,0,8,0,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step246854 : Forces 13 101 12 [3,1,0,10,8,0,0,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step246855 : Forces 13 101 12 [3,1,11,10,8,0,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400959 : Forces 13 101 14 [3,1,0,10,8,11,0,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400960 : Forces 13 101 14 [3,1,13,10,8,11,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400961 : Forces 13 101 14 [3,1,0,10,8,11,13,6,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step400962 : Forces 13 101 14 [3,1,0,10,8,11,0,6,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step342980 : Forces 13 101 13 [3,1,0,10,8,11,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400961⟩, True.intro⟩, step400962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246856 : Forces 13 101 12 [3,1,0,10,8,11,0,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342980
  decide +kernel

theorem step400963 : Forces 13 101 14 [3,1,0,10,8,0,11,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400964 : Forces 13 101 14 [3,1,13,10,8,0,11,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443989 : Forces 13 101 16 [3,1,0,10,8,13,11,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443990 : Forces 13 101 16 [3,1,15,10,8,13,11,6,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x5252),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step443991 : Forces 13 101 16 [3,1,0,10,8,13,11,6,15,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step430965 : Forces 13 101 15 [3,1,0,10,8,13,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step443989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400965 : Forces 13 101 14 [3,1,0,10,8,13,11,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430965
  decide +kernel

theorem step400966 : Forces 13 101 14 [3,1,0,10,8,0,11,6,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step342981 : Forces 13 101 13 [3,1,0,10,8,0,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400964⟩, True.intro⟩, True.intro⟩, step400965⟩, True.intro⟩, True.intro⟩, step400966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246857 : Forces 13 101 12 [3,1,0,10,8,0,11,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342981
  decide +kernel

theorem step246858 : Forces 13 101 12 [3,1,0,10,8,0,0,6,11,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step161870 : Forces 13 101 11 [3,1,0,10,8,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step246854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246855⟩, True.intro⟩, True.intro⟩, step246856⟩, step246857⟩, True.intro⟩, step246858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246859 : Forces 13 101 12 [3,1,0,0,8,10,0,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step246860 : Forces 13 101 12 [3,1,11,0,8,10,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400967 : Forces 13 101 14 [3,1,0,11,8,10,0,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400968 : Forces 13 101 14 [3,1,13,11,8,10,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400969 : Forces 13 101 14 [3,1,0,11,8,10,13,6,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step400970 : Forces 13 101 14 [3,1,0,11,8,10,0,6,13,5,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step342982 : Forces 13 101 13 [3,1,0,11,8,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400969⟩, True.intro⟩, step400970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246861 : Forces 13 101 12 [3,1,0,11,8,10,0,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342982
  decide +kernel

theorem step400971 : Forces 13 101 14 [3,1,0,0,8,10,11,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step400972 : Forces 13 101 14 [3,1,13,0,8,10,11,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400973 : Forces 13 101 14 [3,1,0,13,8,10,11,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step400974 : Forces 13 101 14 [3,1,0,0,8,10,11,6,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step342983 : Forces 13 101 13 [3,1,0,0,8,10,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400972⟩, step400973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246862 : Forces 13 101 12 [3,1,0,0,8,10,11,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342983
  decide +kernel

theorem step246863 : Forces 13 101 12 [3,1,0,0,8,10,0,6,11,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step161871 : Forces 13 101 11 [3,1,0,0,8,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step246859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246860⟩, step246861⟩, True.intro⟩, True.intro⟩, step246862⟩, True.intro⟩, step246863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246864 : Forces 13 101 12 [3,1,0,0,8,0,10,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step246865 : Forces 13 101 12 [3,1,11,0,8,0,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400975 : Forces 13 101 14 [3,1,0,11,8,0,10,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400976 : Forces 13 101 14 [3,1,13,11,8,0,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443992 : Forces 13 101 16 [3,1,0,11,8,13,10,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443993 : Forces 13 101 16 [3,1,15,11,8,13,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step443994 : Forces 13 101 16 [3,1,0,11,8,13,10,6,15,5,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step430966 : Forces 13 101 15 [3,1,0,11,8,13,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step443992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400977 : Forces 13 101 14 [3,1,0,11,8,13,10,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430966
  decide +kernel

theorem step400978 : Forces 13 101 14 [3,1,0,11,8,0,10,6,13,5,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step342984 : Forces 13 101 13 [3,1,0,11,8,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400976⟩, True.intro⟩, True.intro⟩, step400977⟩, True.intro⟩, True.intro⟩, step400978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246866 : Forces 13 101 12 [3,1,0,11,8,0,10,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342984
  decide +kernel

theorem step400979 : Forces 13 101 14 [3,1,0,0,8,11,10,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step400980 : Forces 13 101 14 [3,1,13,0,8,11,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400981 : Forces 13 101 14 [3,1,0,13,8,11,10,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step400982 : Forces 13 101 14 [3,1,0,0,8,11,10,6,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step342985 : Forces 13 101 13 [3,1,0,0,8,11,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400980⟩, step400981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246867 : Forces 13 101 12 [3,1,0,0,8,11,10,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342985
  decide +kernel

theorem step246868 : Forces 13 101 12 [3,1,0,0,8,0,10,6,11,5,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161872 : Forces 13 101 11 [3,1,0,0,8,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step246864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246865⟩, step246866⟩, True.intro⟩, step246867⟩, True.intro⟩, True.intro⟩, step246868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161873 : Forces 13 101 11 [3,1,0,0,8,0,0,6,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step96841 : Forces 13 101 10 [3,1,0,0,8,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step161868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161869⟩, step161870⟩, True.intro⟩, step161871⟩, step161872⟩, True.intro⟩, step161873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47185 : Forces 13 101 9 [3,1,0,0,8,0,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step96841
  decide +kernel

theorem step161874 : Forces 13 101 11 [3,1,0,0,0,8,0,6,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step161875 : Forces 13 101 11 [3,1,10,0,0,8,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step246869 : Forces 13 101 12 [3,1,0,10,0,8,0,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246870 : Forces 13 101 12 [3,1,11,10,0,8,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400983 : Forces 13 101 14 [3,1,0,10,11,8,0,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400984 : Forces 13 101 14 [3,1,13,10,11,8,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400985 : Forces 13 101 14 [3,1,0,10,11,8,13,6,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step400986 : Forces 13 101 14 [3,1,0,10,11,8,0,6,13,5,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step342986 : Forces 13 101 13 [3,1,0,10,11,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400985⟩, True.intro⟩, step400986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246871 : Forces 13 101 12 [3,1,0,10,11,8,0,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342986
  decide +kernel

theorem step400987 : Forces 13 101 14 [3,1,0,10,0,8,11,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400988 : Forces 13 101 14 [3,1,13,10,0,8,11,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443995 : Forces 13 101 16 [3,1,0,10,13,8,11,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443996 : Forces 13 101 16 [3,1,15,10,13,8,11,6,0,5,7,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step443997 : Forces 13 101 16 [3,1,0,10,13,8,11,6,15,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step430967 : Forces 13 101 15 [3,1,0,10,13,8,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step443995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400989 : Forces 13 101 14 [3,1,0,10,13,8,11,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430967
  decide +kernel

theorem step400990 : Forces 13 101 14 [3,1,0,10,0,8,11,6,13,5,7,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step342987 : Forces 13 101 13 [3,1,0,10,0,8,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400988⟩, True.intro⟩, step400989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246872 : Forces 13 101 12 [3,1,0,10,0,8,11,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342987
  decide +kernel

theorem step246873 : Forces 13 101 12 [3,1,0,10,0,8,0,6,11,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161876 : Forces 13 101 11 [3,1,0,10,0,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step246869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246870⟩, True.intro⟩, step246871⟩, True.intro⟩, step246872⟩, True.intro⟩, step246873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246874 : Forces 13 101 12 [3,1,0,0,10,8,0,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step246875 : Forces 13 101 12 [3,1,11,0,10,8,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400991 : Forces 13 101 14 [3,1,0,11,10,8,0,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400992 : Forces 13 101 14 [3,1,13,11,10,8,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400993 : Forces 13 101 14 [3,1,0,11,10,8,13,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step400994 : Forces 13 101 14 [3,1,0,11,10,8,0,6,13,5,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step342988 : Forces 13 101 13 [3,1,0,11,10,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400993⟩, True.intro⟩, step400994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246876 : Forces 13 101 12 [3,1,0,11,10,8,0,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342988
  decide +kernel

theorem step400995 : Forces 13 101 14 [3,1,0,0,10,8,11,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step400996 : Forces 13 101 14 [3,1,13,0,10,8,11,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443998 : Forces 13 101 16 [3,1,0,13,10,8,11,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443999 : Forces 13 101 16 [3,1,15,13,10,8,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step444000 : Forces 13 101 16 [3,1,0,13,10,8,11,6,15,5,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step430968 : Forces 13 101 15 [3,1,0,13,10,8,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step443998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400997 : Forces 13 101 14 [3,1,0,13,10,8,11,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430968
  decide +kernel

theorem step400998 : Forces 13 101 14 [3,1,0,0,10,8,11,6,13,5,7,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step342989 : Forces 13 101 13 [3,1,0,0,10,8,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400996⟩, step400997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246877 : Forces 13 101 12 [3,1,0,0,10,8,11,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342989
  decide +kernel

theorem step246878 : Forces 13 101 12 [3,1,0,0,10,8,0,6,11,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step161877 : Forces 13 101 11 [3,1,0,0,10,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step246874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246875⟩, step246876⟩, True.intro⟩, True.intro⟩, step246877⟩, True.intro⟩, step246878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246879 : Forces 13 101 12 [3,1,0,0,0,8,10,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step246880 : Forces 13 101 12 [3,1,11,0,0,8,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400999 : Forces 13 101 14 [3,1,0,11,0,8,10,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step401000 : Forces 13 101 14 [3,1,13,11,0,8,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step401001 : Forces 13 101 14 [3,1,0,11,13,8,10,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step401002 : Forces 13 101 14 [3,1,0,11,0,8,10,6,13,5,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step342990 : Forces 13 101 13 [3,1,0,11,0,8,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step400999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401000⟩, True.intro⟩, step401001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246881 : Forces 13 101 12 [3,1,0,11,0,8,10,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342990
  decide +kernel

theorem step246882 : Forces 13 101 12 [3,1,0,0,11,8,10,6,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step246883 : Forces 13 101 12 [3,1,0,0,0,8,10,6,11,5,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161878 : Forces 13 101 11 [3,1,0,0,0,8,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step246879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246880⟩, step246881⟩, step246882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161879 : Forces 13 101 11 [3,1,0,0,0,8,0,6,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96842 : Forces 13 101 10 [3,1,0,0,0,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step161874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161875⟩, step161876⟩, step161877⟩, True.intro⟩, step161878⟩, True.intro⟩, step161879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47186 : Forces 13 101 9 [3,1,0,0,0,8,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step96842
  decide +kernel

theorem step47187 : Forces 13 101 9 [3,1,0,0,0,0,8,6,0,5,7,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step47188 : Forces 13 101 9 [3,1,0,0,0,0,0,6,8,5,7,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step20546 : Forces 13 101 8 [3,1,0,0,0,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step47182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47183⟩, step47184⟩, step47185⟩, step47186⟩, step47187⟩, True.intro⟩, step47188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9209 : Forces 13 101 7 [3,1,0,0,0,0,0,0,6,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x19316a18b4954d13cd24418820c2)] ?_
  decide +kernel

theorem step20547 : Forces 13 101 8 [3,1,0,0,0,0,0,0,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x6594d344f2c518828c2),(1,p 0x6534d13cd24418820c2),(1,p 0x4d344f34b1c318818c2)] ?_
  decide +kernel

theorem step20548 : Forces 13 101 8 [3,1,7,0,0,0,0,0,0,5,6,2] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step20549 : Forces 13 101 8 [3,1,0,7,0,0,0,0,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x329a279a294824418820c2),(1666,p 0x9a279a294a),(3334,p 0x2279a294a)] ?_
  decide +kernel

theorem step20550 : Forces 13 101 8 [3,1,0,0,7,0,0,0,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a8a268c628b1c318818c2),(3334,p 0x4d13c63182108)] ?_
  decide +kernel

theorem step96843 : Forces 13 101 10 [3,1,0,0,0,7,0,0,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96844 : Forces 13 101 10 [3,1,9,0,0,7,0,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step96845 : Forces 13 101 10 [3,1,0,9,0,7,0,0,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step96846 : Forces 13 101 10 [3,1,0,0,9,7,0,0,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x1344739c48e18c4),(1,p 0x1344739c2108)] ?_
  decide +kernel

theorem step96847 : Forces 13 101 10 [3,1,0,0,0,7,9,0,0,5,6,2] [] Required := by
  refine priced 8 [(1,p 0x1954841c420c3cd24418820c2),(1,p 0x55121071a48e18c4),(1,p 0x2108162108)] ?_
  decide +kernel

theorem step161880 : Forces 13 101 11 [3,1,0,0,0,7,0,9,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step161881 : Forces 13 101 11 [3,1,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step161882 : Forces 13 101 11 [3,1,0,10,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step161883 : Forces 13 101 11 [3,1,0,0,10,7,0,9,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x12948739c48e18c4),(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step161884 : Forces 13 101 11 [3,1,0,0,0,7,10,9,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x25291648e18c4),(1,p 0x2529162108)] ?_
  decide +kernel

theorem step161885 : Forces 13 101 11 [3,1,0,0,0,7,0,9,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96848 : Forces 13 101 10 [3,1,0,0,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step161880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161881⟩, step161882⟩, step161883⟩, True.intro⟩, step161884⟩, True.intro⟩, step161885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96849 : Forces 13 101 10 [3,1,0,0,0,7,0,0,9,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47189 : Forces 13 101 9 [3,1,0,0,0,7,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step96843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96844⟩, step96845⟩, step96846⟩, True.intro⟩, step96847⟩, step96848⟩, step96849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20551 : Forces 13 101 8 [3,1,0,0,0,7,0,0,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step47189
  decide +kernel

theorem step20552 : Forces 13 101 8 [3,1,0,0,0,0,7,0,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838f2cb1c318818c2),(3334,p 0x4c84206962108)] ?_
  decide +kernel

theorem step96850 : Forces 13 101 10 [3,1,0,0,0,0,0,7,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step96851 : Forces 13 101 10 [3,1,9,0,0,0,0,7,0,5,6,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step96852 : Forces 13 101 10 [3,1,0,9,0,0,0,7,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282279a294824418820c2),(5000,p 0x79a294a)] ?_
  decide +kernel

theorem step161886 : Forces 13 101 11 [3,1,0,0,9,0,0,7,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step161887 : Forces 13 101 11 [3,1,10,0,9,0,0,7,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step161888 : Forces 13 101 11 [3,1,0,10,9,0,0,7,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98941344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step342991 : Forces 13 101 13 [3,1,0,0,9,10,0,7,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step342992 : Forces 13 101 13 [3,1,12,0,9,10,0,7,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step430969 : Forces 13 101 15 [3,1,0,12,9,10,0,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step430970 : Forces 13 101 15 [3,1,14,12,9,10,0,7,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0xa4a439ce)] ?_
  decide +kernel

theorem step430971 : Forces 13 101 15 [3,1,0,12,9,10,14,7,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step430972 : Forces 13 101 15 [3,1,0,12,9,10,0,7,14,5,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step401003 : Forces 13 101 14 [3,1,0,12,9,10,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step430969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430971⟩, True.intro⟩, step430972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342993 : Forces 13 101 13 [3,1,0,12,9,10,0,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step401003
  decide +kernel

theorem step342994 : Forces 13 101 13 [3,1,0,0,9,10,12,7,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step342995 : Forces 13 101 13 [3,1,0,0,9,10,0,7,12,5,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step246884 : Forces 13 101 12 [3,1,0,0,9,10,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step342991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342992⟩, step342993⟩, True.intro⟩, True.intro⟩, step342994⟩, True.intro⟩, step342995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161889 : Forces 13 101 11 [3,1,0,0,9,10,0,7,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step246884
  decide +kernel

theorem step161890 : Forces 13 101 11 [3,1,0,0,9,0,10,7,0,5,6,2] [] Required := by
  refine priced 10002 [(667,p 0xc98940a49c890628d2c518820c2),(666,p 0x5494a078c628b1c318818c2),(1334,p 0x12948631848e18c4),(2000,p 0x63182108)] ?_
  decide +kernel

theorem step161891 : Forces 13 101 11 [3,1,0,0,9,0,0,7,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step96853 : Forces 13 101 10 [3,1,0,0,9,0,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step161886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161887⟩, step161888⟩, True.intro⟩, step161889⟩, step161890⟩, True.intro⟩, step161891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161892 : Forces 13 101 11 [3,1,0,0,0,9,0,7,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step161893 : Forces 13 101 11 [3,1,10,0,0,9,0,7,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step161894 : Forces 13 101 11 [3,1,0,10,0,9,0,7,0,5,6,2] [] Required := by
  refine priced 8 [(1,p 0xc96941120e61a314824418820c2),(1,p 0x94a439ce14a50e18c4),(3,p 0x739c294a)] ?_
  decide +kernel

theorem step342996 : Forces 13 101 13 [3,1,0,0,10,9,0,7,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step342997 : Forces 13 101 13 [3,1,12,0,10,9,0,7,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step430973 : Forces 13 101 15 [3,1,0,12,10,9,0,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step430974 : Forces 13 101 15 [3,1,14,12,10,9,0,7,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0xa4a439ce)] ?_
  decide +kernel

theorem step444001 : Forces 13 101 16 [3,1,0,12,10,9,14,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444002 : Forces 13 101 16 [3,1,15,12,10,9,14,7,0,5,6,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step444003 : Forces 13 101 16 [3,1,0,12,10,9,14,7,15,5,6,2] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step430975 : Forces 13 101 15 [3,1,0,12,10,9,14,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step444001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430976 : Forces 13 101 15 [3,1,0,12,10,9,0,7,14,5,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step401004 : Forces 13 101 14 [3,1,0,12,10,9,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step430973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430975⟩, True.intro⟩, step430976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342998 : Forces 13 101 13 [3,1,0,12,10,9,0,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step401004
  decide +kernel

theorem step342999 : Forces 13 101 13 [3,1,0,0,10,9,12,7,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step343000 : Forces 13 101 13 [3,1,0,0,10,9,0,7,12,5,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step246885 : Forces 13 101 12 [3,1,0,0,10,9,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step342996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342997⟩, step342998⟩, True.intro⟩, True.intro⟩, step342999⟩, True.intro⟩, step343000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161895 : Forces 13 101 11 [3,1,0,0,10,9,0,7,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step246885
  decide +kernel

theorem step161896 : Forces 13 101 11 [3,1,0,0,0,9,10,7,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x25291648e18c4),(1,p 0x2529162108)] ?_
  decide +kernel

theorem step161897 : Forces 13 101 11 [3,1,0,0,0,9,0,7,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96854 : Forces 13 101 10 [3,1,0,0,0,9,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step161892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161893⟩, step161894⟩, step161895⟩, True.intro⟩, step161896⟩, True.intro⟩, step161897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96855 : Forces 13 101 10 [3,1,0,0,0,0,9,7,0,5,6,2] [] Required := by
  refine priced 10001 [(323,p 0x19312818939344f2c518828c2),(322,p 0x19312814939144d24418820c2),(2581,p 0x94a469648e18c4),(2258,p 0x6962108)] ?_
  decide +kernel

theorem step96856 : Forces 13 101 10 [3,1,0,0,0,0,0,7,9,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step47190 : Forces 13 101 9 [3,1,0,0,0,0,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step96850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96851⟩, step96852⟩, step96853⟩, step96854⟩, step96855⟩, True.intro⟩, step96856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20553 : Forces 13 101 8 [3,1,0,0,0,0,0,7,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step47190
  decide +kernel

theorem step20554 : Forces 13 101 8 [3,1,0,0,0,0,0,0,7,5,6,2] [] Required := by
  refine priced 9999 [(588,p 0x1955144f2c518820c2),(588,p 0x154513cd24418820c2),(589,p 0x1144f34b1c318818c2)] ?_
  decide +kernel

theorem step9210 : Forces 13 101 7 [3,1,0,0,0,0,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step20547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20548⟩, step20549⟩, step20550⟩, step20551⟩, step20552⟩, step20553⟩, step20554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9211 : Forces 13 101 7 [3,1,0,0,0,0,0,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0x196594d344f2c518828c2),(1,p 0x196534d13cd24418820c2),(1,p 0x194d344f34b1c318818c2)] ?_
  decide +kernel

theorem step9212 : Forces 13 101 7 [3,1,6,0,0,0,0,0,0,0,5,2] [] Required := by
  refine collision 1 3 10 12 7 ?_
  decide +kernel

theorem step47191 : Forces 13 101 9 [3,1,0,6,0,0,0,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step47192 : Forces 13 101 9 [3,1,8,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(251,p 0x6596554d118a40c51862882942),(171,p 0x6596534d118a40c51862882942),(251,p 0x65955344f14a40a51852882942),(164,p 0x32ca69a278a520528c2944),(178,p 0xcaa9a689e2948),(105,p 0xcaa9a289a2948),(171,p 0x32aa68a2314a),(181,p 0x32aa689e314a),(101,p 0x329a689e314a),(4,p 0x329a289e314a),(177,p 0x2e9a289e314a),(321,p 0x94a479a294a)] ?_
  decide +kernel

end Pure13L101
