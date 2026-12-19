import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26458 : Forces 13 101 9 [1,4,0,6,0,2,0,0,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step26459 : Forces 13 101 9 [1,4,8,6,0,2,0,0,0,0,7,3] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step26460 : Forces 13 101 9 [1,4,0,6,8,2,0,0,0,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step26461 : Forces 13 101 9 [1,4,0,6,0,2,8,0,0,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step57815 : Forces 13 101 10 [1,4,0,6,0,2,0,8,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57816 : Forces 13 101 10 [1,4,9,6,0,2,0,8,0,0,7,3] [] Required := by
  refine priced 10003 [(385,p 0x1964c4a099273111ca40c51862883142),(384,p 0x32b92941120e61a3148),(1154,p 0x32a92941120e61a2948)] ?_
  decide +kernel

theorem step57817 : Forces 13 101 10 [1,4,0,6,9,2,0,8,0,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0x1964c4a0992730839441c834618830c2),(769,p 0x324a523c739818c6),(770,p 0x5494a439ce),(769,p 0x4a52)] ?_
  decide +kernel

theorem step264889 : Forces 13 101 13 [1,4,0,6,0,2,9,8,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step264890 : Forces 13 101 13 [1,4,12,6,0,2,9,8,0,0,7,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step264891 : Forces 13 101 13 [1,4,0,6,12,2,9,8,0,0,7,3] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a483c718838c2),(1250,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step354865 : Forces 13 101 14 [1,4,0,6,0,2,9,8,12,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354866 : Forces 13 101 14 [1,4,13,6,0,2,9,8,12,0,7,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step354867 : Forces 13 101 14 [1,4,0,6,13,2,9,8,12,0,7,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step354868 : Forces 13 101 14 [1,4,0,6,0,2,9,8,12,13,7,3] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step264892 : Forces 13 101 13 [1,4,0,6,0,2,9,8,12,0,7,3] [] Required := by
  refine splitGap ?_ step354865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354866⟩, True.intro⟩, step354867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264893 : Forces 13 101 13 [1,4,0,6,0,2,9,8,0,12,7,3] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step176985 : Forces 13 101 12 [1,4,0,6,0,2,9,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step264889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264890⟩, True.intro⟩, step264891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264892⟩, step264893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110103 : Forces 13 101 11 [1,4,0,6,0,2,9,8,0,0,7,3] [] Required := by
  refine advance 5 7 ?_ step176985
  decide +kernel

theorem step57818 : Forces 13 101 10 [1,4,0,6,0,2,9,8,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110103
  decide +kernel

theorem step176986 : Forces 13 101 12 [1,4,0,6,0,2,0,8,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176987 : Forces 13 101 12 [1,4,11,6,0,2,0,8,9,0,7,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step176988 : Forces 13 101 12 [1,4,0,6,11,2,0,8,9,0,7,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step264894 : Forces 13 101 13 [1,4,0,6,0,2,11,8,9,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step264895 : Forces 13 101 13 [1,4,12,6,0,2,11,8,9,0,7,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step264896 : Forces 13 101 13 [1,4,0,6,12,2,11,8,9,0,7,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40b51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step264897 : Forces 13 101 13 [1,4,0,6,0,2,11,8,9,12,7,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step176989 : Forces 13 101 12 [1,4,0,6,0,2,11,8,9,0,7,3] [] Required := by
  refine splitGap ?_ step264894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264895⟩, True.intro⟩, step264896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264898 : Forces 13 101 13 [1,4,0,6,0,2,0,8,9,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step264899 : Forces 13 101 13 [1,4,12,6,0,2,0,8,9,11,7,3] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step264900 : Forces 13 101 13 [1,4,0,6,12,2,0,8,9,11,7,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step264901 : Forces 13 101 13 [1,4,0,6,0,2,12,8,9,11,7,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step176990 : Forces 13 101 12 [1,4,0,6,0,2,0,8,9,11,7,3] [] Required := by
  refine splitGap ?_ step264898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264899⟩, True.intro⟩, step264900⟩, True.intro⟩, step264901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110104 : Forces 13 101 11 [1,4,0,6,0,2,0,8,9,0,7,3] [] Required := by
  refine splitGap ?_ step176986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176987⟩, True.intro⟩, step176988⟩, True.intro⟩, step176989⟩, True.intro⟩, True.intro⟩, step176990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57819 : Forces 13 101 10 [1,4,0,6,0,2,0,8,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110104
  decide +kernel

theorem step176991 : Forces 13 101 12 [1,4,0,6,0,2,0,8,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176992 : Forces 13 101 12 [1,4,11,6,0,2,0,8,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step176993 : Forces 13 101 12 [1,4,0,6,11,2,0,8,0,9,7,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step176994 : Forces 13 101 12 [1,4,0,6,0,2,11,8,0,9,7,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176995 : Forces 13 101 12 [1,4,0,6,0,2,0,8,11,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step110105 : Forces 13 101 11 [1,4,0,6,0,2,0,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step176991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176992⟩, True.intro⟩, step176993⟩, True.intro⟩, step176994⟩, True.intro⟩, step176995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57820 : Forces 13 101 10 [1,4,0,6,0,2,0,8,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step110105
  decide +kernel

theorem step26462 : Forces 13 101 9 [1,4,0,6,0,2,0,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step57815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57816⟩, True.intro⟩, step57817⟩, True.intro⟩, step57818⟩, True.intro⟩, step57819⟩, step57820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57821 : Forces 13 101 10 [1,4,0,6,0,2,0,0,8,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57822 : Forces 13 101 10 [1,4,9,6,0,2,0,0,8,0,7,3] [] Required := by
  refine priced 10003 [(385,p 0x1931493299273111ca40c51862883142),(384,p 0x325a924d120e61a3148),(1154,p 0x3252924d120e61a2948)] ?_
  decide +kernel

theorem step57823 : Forces 13 101 10 [1,4,0,6,9,2,0,0,8,0,7,3] [] Required := by
  refine priced 10002 [(556,p 0x19314932a94730939441c83c618830c2),(185,p 0x19314932992730839439c834618830c2),(92,p 0x19314926890730739439c824418820c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step57824 : Forces 13 101 10 [1,4,0,6,0,2,9,0,8,0,7,3] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step176996 : Forces 13 101 12 [1,4,0,6,0,2,0,9,8,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176997 : Forces 13 101 12 [1,4,11,6,0,2,0,9,8,0,7,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step176998 : Forces 13 101 12 [1,4,0,6,11,2,0,9,8,0,7,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step264902 : Forces 13 101 13 [1,4,0,6,0,2,11,9,8,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step264903 : Forces 13 101 13 [1,4,12,6,0,2,11,9,8,0,7,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step264904 : Forces 13 101 13 [1,4,0,6,12,2,11,9,8,0,7,3] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step264905 : Forces 13 101 13 [1,4,0,6,0,2,11,9,8,12,7,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step176999 : Forces 13 101 12 [1,4,0,6,0,2,11,9,8,0,7,3] [] Required := by
  refine splitGap ?_ step264902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264903⟩, True.intro⟩, step264904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264906 : Forces 13 101 13 [1,4,0,6,0,2,0,9,8,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step264907 : Forces 13 101 13 [1,4,12,6,0,2,0,9,8,11,7,3] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step264908 : Forces 13 101 13 [1,4,0,6,12,2,0,9,8,11,7,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step264909 : Forces 13 101 13 [1,4,0,6,0,2,12,9,8,11,7,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step177000 : Forces 13 101 12 [1,4,0,6,0,2,0,9,8,11,7,3] [] Required := by
  refine splitGap ?_ step264906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264907⟩, True.intro⟩, step264908⟩, True.intro⟩, step264909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110106 : Forces 13 101 11 [1,4,0,6,0,2,0,9,8,0,7,3] [] Required := by
  refine splitGap ?_ step176996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176997⟩, True.intro⟩, step176998⟩, True.intro⟩, step176999⟩, True.intro⟩, True.intro⟩, step177000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57825 : Forces 13 101 10 [1,4,0,6,0,2,0,9,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110106
  decide +kernel

theorem step177001 : Forces 13 101 12 [1,4,0,6,0,2,0,0,8,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177002 : Forces 13 101 12 [1,4,11,6,0,2,0,0,8,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177003 : Forces 13 101 12 [1,4,0,6,11,2,0,0,8,9,7,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step177004 : Forces 13 101 12 [1,4,0,6,0,2,11,0,8,9,7,3] [] Required := by
  refine priced 10002 [(1111,p 0x2a4a0e25061e394824418820c2),(556,p 0x26420e21061e394824418820c2)] ?_
  decide +kernel

theorem step177005 : Forces 13 101 12 [1,4,0,6,0,2,0,11,8,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step110107 : Forces 13 101 11 [1,4,0,6,0,2,0,0,8,9,7,3] [] Required := by
  refine splitGap ?_ step177001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177002⟩, True.intro⟩, step177003⟩, True.intro⟩, step177004⟩, step177005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57826 : Forces 13 101 10 [1,4,0,6,0,2,0,0,8,9,7,3] [] Required := by
  refine advance 10 12 ?_ step110107
  decide +kernel

theorem step26463 : Forces 13 101 9 [1,4,0,6,0,2,0,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step57821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57822⟩, True.intro⟩, step57823⟩, True.intro⟩, step57824⟩, step57825⟩, True.intro⟩, step57826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57827 : Forces 13 101 10 [1,4,0,6,0,2,0,0,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57828 : Forces 13 101 10 [1,4,9,6,0,2,0,0,0,8,7,3] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step57829 : Forces 13 101 10 [1,4,0,6,9,2,0,0,0,8,7,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step264910 : Forces 13 101 13 [1,4,0,6,0,2,9,0,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step264911 : Forces 13 101 13 [1,4,12,6,0,2,9,0,0,8,7,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step264912 : Forces 13 101 13 [1,4,0,6,12,2,9,0,0,8,7,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step354869 : Forces 13 101 14 [1,4,0,6,0,2,9,12,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step354870 : Forces 13 101 14 [1,4,13,6,0,2,9,12,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step354871 : Forces 13 101 14 [1,4,0,6,13,2,9,12,0,8,7,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step354872 : Forces 13 101 14 [1,4,0,6,0,2,9,12,13,8,7,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step264913 : Forces 13 101 13 [1,4,0,6,0,2,9,12,0,8,7,3] [] Required := by
  refine splitGap ?_ step354869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354870⟩, True.intro⟩, step354871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264914 : Forces 13 101 13 [1,4,0,6,0,2,9,0,12,8,7,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step177006 : Forces 13 101 12 [1,4,0,6,0,2,9,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step264910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264911⟩, True.intro⟩, step264912⟩, True.intro⟩, True.intro⟩, step264913⟩, step264914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110108 : Forces 13 101 11 [1,4,0,6,0,2,9,0,0,8,7,3] [] Required := by
  refine advance 5 7 ?_ step177006
  decide +kernel

theorem step57830 : Forces 13 101 10 [1,4,0,6,0,2,9,0,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step110108
  decide +kernel

theorem step177007 : Forces 13 101 12 [1,4,0,6,0,2,0,9,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177008 : Forces 13 101 12 [1,4,11,6,0,2,0,9,0,8,7,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step264915 : Forces 13 101 13 [1,4,0,6,11,2,0,9,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step264916 : Forces 13 101 13 [1,4,12,6,11,2,0,9,0,8,7,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step444937 : Forces 13 101 17 [1,4,0,6,11,2,12,9,0,8,7,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444938 : Forces 13 101 17 [1,4,16,6,11,2,12,9,0,8,7,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step444939 : Forces 13 101 17 [1,4,0,6,11,2,12,9,16,8,7,3] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step433354 : Forces 13 101 16 [1,4,0,6,11,2,12,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step444937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406797 : Forces 13 101 15 [1,4,0,6,11,2,12,9,0,8,7,3] [] Required := by
  refine advance 9 11 ?_ step433354
  decide +kernel

theorem step354873 : Forces 13 101 14 [1,4,0,6,11,2,12,9,0,8,7,3] [] Required := by
  refine advance 5 7 ?_ step406797
  decide +kernel

theorem step264917 : Forces 13 101 13 [1,4,0,6,11,2,12,9,0,8,7,3] [] Required := by
  refine advance 4 6 ?_ step354873
  decide +kernel

theorem step406798 : Forces 13 101 15 [1,4,0,6,11,2,0,9,12,8,7,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step406799 : Forces 13 101 15 [1,4,14,6,11,2,0,9,12,8,7,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step406800 : Forces 13 101 15 [1,4,0,6,11,2,14,9,12,8,7,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step354874 : Forces 13 101 14 [1,4,0,6,11,2,0,9,12,8,7,3] [] Required := by
  refine splitGap ?_ step406798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264918 : Forces 13 101 13 [1,4,0,6,11,2,0,9,12,8,7,3] [] Required := by
  refine advance 4 6 ?_ step354874
  decide +kernel

theorem step177009 : Forces 13 101 12 [1,4,0,6,11,2,0,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step264915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264917⟩, True.intro⟩, step264918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264919 : Forces 13 101 13 [1,4,0,6,0,2,11,9,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step264920 : Forces 13 101 13 [1,4,12,6,0,2,11,9,0,8,7,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step264921 : Forces 13 101 13 [1,4,0,6,12,2,11,9,0,8,7,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step264922 : Forces 13 101 13 [1,4,0,6,0,2,11,9,12,8,7,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step177010 : Forces 13 101 12 [1,4,0,6,0,2,11,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step264919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264920⟩, True.intro⟩, step264921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264923 : Forces 13 101 13 [1,4,0,6,0,2,0,9,11,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step264924 : Forces 13 101 13 [1,4,12,6,0,2,0,9,11,8,7,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step264925 : Forces 13 101 13 [1,4,0,6,12,2,0,9,11,8,7,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step264926 : Forces 13 101 13 [1,4,0,6,0,2,12,9,11,8,7,3] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step177011 : Forces 13 101 12 [1,4,0,6,0,2,0,9,11,8,7,3] [] Required := by
  refine splitGap ?_ step264923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264924⟩, True.intro⟩, step264925⟩, True.intro⟩, step264926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110109 : Forces 13 101 11 [1,4,0,6,0,2,0,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step177007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177008⟩, True.intro⟩, step177009⟩, True.intro⟩, step177010⟩, True.intro⟩, step177011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57831 : Forces 13 101 10 [1,4,0,6,0,2,0,9,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step110109
  decide +kernel

theorem step177012 : Forces 13 101 12 [1,4,0,6,0,2,0,0,9,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177013 : Forces 13 101 12 [1,4,11,6,0,2,0,0,9,8,7,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step177014 : Forces 13 101 12 [1,4,0,6,11,2,0,0,9,8,7,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step177015 : Forces 13 101 12 [1,4,0,6,0,2,11,0,9,8,7,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step264927 : Forces 13 101 13 [1,4,0,6,0,2,0,11,9,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step264928 : Forces 13 101 13 [1,4,12,6,0,2,0,11,9,8,7,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step264929 : Forces 13 101 13 [1,4,0,6,12,2,0,11,9,8,7,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step264930 : Forces 13 101 13 [1,4,0,6,0,2,12,11,9,8,7,3] [] Required := by
  refine priced 10 [(1,p 0x1e314824418820c2),(1,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step177016 : Forces 13 101 12 [1,4,0,6,0,2,0,11,9,8,7,3] [] Required := by
  refine splitGap ?_ step264927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264928⟩, True.intro⟩, step264929⟩, True.intro⟩, step264930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110110 : Forces 13 101 11 [1,4,0,6,0,2,0,0,9,8,7,3] [] Required := by
  refine splitGap ?_ step177012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177013⟩, True.intro⟩, step177014⟩, True.intro⟩, step177015⟩, step177016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57832 : Forces 13 101 10 [1,4,0,6,0,2,0,0,9,8,7,3] [] Required := by
  refine advance 10 12 ?_ step110110
  decide +kernel

theorem step26464 : Forces 13 101 9 [1,4,0,6,0,2,0,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step57827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57828⟩, True.intro⟩, step57829⟩, True.intro⟩, step57830⟩, step57831⟩, step57832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12017 : Forces 13 101 8 [1,4,0,6,0,2,0,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step26458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26459⟩, True.intro⟩, step26460⟩, True.intro⟩, step26461⟩, step26462⟩, step26463⟩, step26464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12018 : Forces 13 101 8 [1,4,0,0,6,2,0,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f2c518828c2),(1,p 0x196594d320e60e728d24418820c2),(1,p 0xcb29a688e730b1c318818c2)] ?_
  decide +kernel

theorem step12019 : Forces 13 101 8 [1,4,7,0,6,2,0,0,0,0,0,3] [] Required := by
  refine priced 9999 [(364,p 0xcb2cb2a94730939478c41862083102),(363,p 0xcb2cb2992730839468c41862083102),(909,p 0xcae9a278e73073942108),(728,p 0x32aa64210)] ?_
  decide +kernel

theorem step12020 : Forces 13 101 8 [1,4,0,7,6,2,0,0,0,0,0,3] [] Required := by
  refine priced 10000 [(152,p 0xcb2cb2a94730939441c834618830c2),(681,p 0xcb2caa992730839441c834618830c2),(606,p 0x32caa89e39cc),(1137,p 0x32aa64210)] ?_
  decide +kernel

theorem step12021 : Forces 13 101 8 [1,4,0,0,6,2,7,0,0,0,0,3] [] Required := by
  refine priced 10002 [(494,p 0xcb2cb25a0e29061482913c718838c2),(247,p 0x32caa990838b1c318818c2),(370,p 0x32ca6990838b1c318818c2),(185,p 0xcb2990840b1c318818c2),(62,p 0x32aa642101c318818c2),(864,p 0xcaa4a52)] ?_
  decide +kernel

theorem step12022 : Forces 13 101 8 [1,4,0,0,6,2,0,7,0,0,0,3] [] Required := by
  refine priced 10002 [(690,p 0xcb2c98941528e612728f34618830c2),(344,p 0xcb2a92941120e60e728d1c318818c2),(690,p 0x64a52818c6),(345,p 0x2e5294),(1379,p 0x5ad6)] ?_
  decide +kernel

theorem step12023 : Forces 13 101 8 [1,4,0,0,6,2,0,0,7,0,0,3] [] Required := by
  refine priced 10003 [(333,p 0xcb2629265528e612728f34618830c2),(334,p 0xcb2629265524e612728f34618830c2),(333,p 0xcb25a924d11ce60e728b1c318818c2),(333,p 0xcb252924cf1ce60e728b1c318818c2),(1667,p 0x5ad6)] ?_
  decide +kernel

theorem step57833 : Forces 13 101 10 [1,4,0,0,6,2,0,0,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step57834 : Forces 13 101 10 [1,4,9,0,6,2,0,0,0,7,0,3] [] Required := by
  refine priced 9998 [(714,p 0x64c5a8cb2a94730939478c41862083102),(715,p 0x3262d44d13c73982108)] ?_
  decide +kernel

theorem step57835 : Forces 13 101 10 [1,4,0,9,6,2,0,0,0,7,0,3] [] Required := by
  refine priced 9998 [(641,p 0x64c5a8cb2a94730939441c83c618830c2),(128,p 0x64c5a8ba6890730839439c83c618830c2)] ?_
  decide +kernel

theorem step57836 : Forces 13 101 10 [1,4,0,0,6,2,9,0,0,7,0,3] [] Required := by
  refine priced 10004 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(83,p 0x64c5a8caa4a0e210610828f34618830c2),(500,p 0x19316a2a990838b1c318818c2),(417,p 0x64c5a8a90840b1c318818c2)] ?_
  decide +kernel

theorem step57837 : Forces 13 101 10 [1,4,0,0,6,2,0,9,0,7,0,3] [] Required := by
  refine priced 5001 [(345,p 0x64c5a8c98941528e612728f34618830c2),(172,p 0x64c5a8a92941120e60e728d1c318818c2),(345,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step57838 : Forces 13 101 10 [1,4,0,0,6,2,0,0,9,7,0,3] [] Required := by
  refine priced 10003 [(580,p 0x64c5a862d265528e612728f34618830c2),(145,p 0x64c5a862d255120e60e728d1c318818c2),(579,p 0x3262d44cf1ce60e728d1c318818c2),(290,p 0x19316a2678e73091c318818c2)] ?_
  decide +kernel

theorem step110111 : Forces 13 101 11 [1,4,0,0,6,2,0,0,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step110112 : Forces 13 101 11 [1,4,10,0,6,2,0,0,0,7,9,3] [] Required := by
  refine priced 2 [(1,p 0x4d13c73982108),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step110113 : Forces 13 101 11 [1,4,0,10,6,2,0,0,0,7,9,3] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step110114 : Forces 13 101 11 [1,4,0,0,6,2,10,0,0,7,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step177017 : Forces 13 101 12 [1,4,0,0,6,2,0,10,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step177018 : Forces 13 101 12 [1,4,11,0,6,2,0,10,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177019 : Forces 13 101 12 [1,4,0,11,6,2,0,10,0,7,9,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step177020 : Forces 13 101 12 [1,4,0,0,6,2,11,10,0,7,9,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step354875 : Forces 13 101 14 [1,4,0,0,6,2,0,10,11,7,9,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354876 : Forces 13 101 14 [1,4,13,0,6,2,0,10,11,7,9,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step354877 : Forces 13 101 14 [1,4,0,13,6,2,0,10,11,7,9,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step354878 : Forces 13 101 14 [1,4,0,0,6,2,13,10,11,7,9,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step264931 : Forces 13 101 13 [1,4,0,0,6,2,0,10,11,7,9,3] [] Required := by
  refine splitGap ?_ step354875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354876⟩, step354877⟩, True.intro⟩, True.intro⟩, step354878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177021 : Forces 13 101 12 [1,4,0,0,6,2,0,10,11,7,9,3] [] Required := by
  refine advance 10 12 ?_ step264931
  decide +kernel

theorem step110115 : Forces 13 101 11 [1,4,0,0,6,2,0,10,0,7,9,3] [] Required := by
  refine splitGap ?_ step177017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177018⟩, step177019⟩, True.intro⟩, True.intro⟩, step177020⟩, True.intro⟩, step177021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110116 : Forces 13 101 11 [1,4,0,0,6,2,0,0,10,7,9,3] [] Required := by
  refine priced 10005 [(541,p 0x65528e612728f34618830c2),(270,p 0x55120e60e728d24318818c2),(540,p 0x4cf1ce60e728d1c318818c2),(271,p 0x2678e73091c318818c2)] ?_
  decide +kernel

theorem step57839 : Forces 13 101 10 [1,4,0,0,6,2,0,0,0,7,9,3] [] Required := by
  refine splitGap ?_ step110111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110112⟩, step110113⟩, True.intro⟩, True.intro⟩, step110114⟩, step110115⟩, step110116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26465 : Forces 13 101 9 [1,4,0,0,6,2,0,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step57833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57834⟩, step57835⟩, True.intro⟩, True.intro⟩, step57836⟩, step57837⟩, step57838⟩, True.intro⟩, step57839⟩, True.intro⟩
  decide +kernel

theorem step12024 : Forces 13 101 8 [1,4,0,0,6,2,0,0,0,7,0,3] [] Required := by
  refine advance 4 6 ?_ step26465
  decide +kernel

theorem step57840 : Forces 13 101 10 [1,4,0,0,6,2,0,0,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step57841 : Forces 13 101 10 [1,4,9,0,6,2,0,0,0,0,7,3] [] Required := by
  refine priced 10000 [(625,p 0x32cb2992730839468c41862083102),(937,p 0x174d13c73982108),(1563,p 0x154d13c73982108),(937,p 0xaa64210)] ?_
  decide +kernel

theorem step57842 : Forces 13 101 10 [1,4,0,9,6,2,0,0,0,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0x32cb2992730839441c834618830c2),(769,p 0x194d13c739818c6),(770,p 0x2a9a239ce),(769,p 0x4a52)] ?_
  decide +kernel

theorem step57843 : Forces 13 101 10 [1,4,0,0,6,2,9,0,0,0,7,3] [] Required := by
  refine priced 10000 [(357,p 0x32cb2520e25061282913c618830c2),(1072,p 0xcaa990838d1c318818c2),(714,p 0xca6990838b1c318818c2),(1071,p 0x4a52)] ?_
  decide +kernel

theorem step177022 : Forces 13 101 12 [1,4,0,0,6,2,0,9,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step177023 : Forces 13 101 12 [1,4,11,0,6,2,0,9,0,0,7,3] [] Required := by
  refine priced 16 [(1,p 0x1964c4a0992730939478c41862083102),(3,p 0x2a4a523c73982108),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step177024 : Forces 13 101 12 [1,4,0,11,6,2,0,9,0,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0x1964c4a0992730839441c834618830c2),(769,p 0xb92948739c18c6),(1539,p 0x5494a439ce)] ?_
  decide +kernel

theorem step177025 : Forces 13 101 12 [1,4,0,0,6,2,11,9,0,0,7,3] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x32a92940d1c318818c2),(833,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step264932 : Forces 13 101 13 [1,4,0,0,6,2,0,9,11,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step354879 : Forces 13 101 14 [1,4,12,0,6,2,0,9,11,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354880 : Forces 13 101 14 [1,4,12,13,6,2,0,9,11,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x64c52462904c939841ca),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step406801 : Forces 13 101 15 [1,4,12,0,6,2,13,9,11,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406802 : Forces 13 101 15 [1,4,12,14,6,2,13,9,11,0,7,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step406803 : Forces 13 101 15 [1,4,12,0,6,2,13,9,11,14,7,3] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step354881 : Forces 13 101 14 [1,4,12,0,6,2,13,9,11,0,7,3] [] Required := by
  refine splitGap ?_ step406801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354882 : Forces 13 101 14 [1,4,12,0,6,2,0,9,11,13,7,3] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step264933 : Forces 13 101 13 [1,4,12,0,6,2,0,9,11,0,7,3] [] Required := by
  refine splitGap ?_ step354879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354880⟩, True.intro⟩, True.intro⟩, step354881⟩, True.intro⟩, True.intro⟩, step354882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264934 : Forces 13 101 13 [1,4,0,12,6,2,0,9,11,0,7,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step264935 : Forces 13 101 13 [1,4,0,0,6,2,12,9,11,0,7,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step354883 : Forces 13 101 14 [1,4,0,0,6,2,0,9,11,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step406804 : Forces 13 101 15 [1,4,13,0,6,2,0,9,11,12,7,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406805 : Forces 13 101 15 [1,4,13,14,6,2,0,9,11,12,7,3] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step406806 : Forces 13 101 15 [1,4,13,0,6,2,14,9,11,12,7,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step354884 : Forces 13 101 14 [1,4,13,0,6,2,0,9,11,12,7,3] [] Required := by
  refine splitGap ?_ step406804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406805⟩, True.intro⟩, True.intro⟩, step406806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354885 : Forces 13 101 14 [1,4,0,13,6,2,0,9,11,12,7,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step354886 : Forces 13 101 14 [1,4,0,0,6,2,13,9,11,12,7,3] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step264936 : Forces 13 101 13 [1,4,0,0,6,2,0,9,11,12,7,3] [] Required := by
  refine splitGap ?_ step354883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354884⟩, step354885⟩, True.intro⟩, True.intro⟩, step354886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177026 : Forces 13 101 12 [1,4,0,0,6,2,0,9,11,0,7,3] [] Required := by
  refine splitGap ?_ step264932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264933⟩, step264934⟩, True.intro⟩, True.intro⟩, step264935⟩, True.intro⟩, True.intro⟩, step264936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264937 : Forces 13 101 13 [1,4,0,0,6,2,0,9,0,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step354887 : Forces 13 101 14 [1,4,12,0,6,2,0,9,0,11,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step354888 : Forces 13 101 14 [1,4,12,13,6,2,0,9,0,11,7,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step354889 : Forces 13 101 14 [1,4,12,0,6,2,13,9,0,11,7,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step406807 : Forces 13 101 15 [1,4,12,0,6,2,0,9,13,11,7,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406808 : Forces 13 101 15 [1,4,12,14,6,2,0,9,13,11,7,3] [] Required := by
  refine collision 2 6 8 12 34 ?_
  decide +kernel

theorem step406809 : Forces 13 101 15 [1,4,12,0,6,2,14,9,13,11,7,3] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step354890 : Forces 13 101 14 [1,4,12,0,6,2,0,9,13,11,7,3] [] Required := by
  refine splitGap ?_ step406807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406808⟩, True.intro⟩, True.intro⟩, step406809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264938 : Forces 13 101 13 [1,4,12,0,6,2,0,9,0,11,7,3] [] Required := by
  refine splitGap ?_ step354887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354888⟩, True.intro⟩, True.intro⟩, step354889⟩, True.intro⟩, step354890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264939 : Forces 13 101 13 [1,4,0,12,6,2,0,9,0,11,7,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step264940 : Forces 13 101 13 [1,4,0,0,6,2,12,9,0,11,7,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step264941 : Forces 13 101 13 [1,4,0,0,6,2,0,9,12,11,7,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step177027 : Forces 13 101 12 [1,4,0,0,6,2,0,9,0,11,7,3] [] Required := by
  refine splitGap ?_ step264937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264938⟩, step264939⟩, True.intro⟩, True.intro⟩, step264940⟩, True.intro⟩, step264941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110117 : Forces 13 101 11 [1,4,0,0,6,2,0,9,0,0,7,3] [] Required := by
  refine splitGap ?_ step177022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177023⟩, step177024⟩, True.intro⟩, True.intro⟩, step177025⟩, True.intro⟩, step177026⟩, step177027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57844 : Forces 13 101 10 [1,4,0,0,6,2,0,9,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110117
  decide +kernel

theorem step177028 : Forces 13 101 12 [1,4,0,0,6,2,0,0,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step177029 : Forces 13 101 12 [1,4,11,0,6,2,0,0,9,0,7,3] [] Required := by
  refine priced 16 [(1,p 0x19314932992730939478c41862083102),(3,p 0x14a5113c73982108),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step177030 : Forces 13 101 12 [1,4,0,11,6,2,0,0,9,0,7,3] [] Required := by
  refine priced 9999 [(521,p 0x19314932a94730939441c834618830c2),(312,p 0x1931492a992730839439c834618830c2),(209,p 0xa52889e39cc)] ?_
  decide +kernel

theorem step264942 : Forces 13 101 13 [1,4,0,0,6,2,11,0,9,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step264943 : Forces 13 101 13 [1,4,12,0,6,2,11,0,9,0,7,3] [] Required := by
  refine priced 9998 [(588,p 0xc98a499250712830941478c41862083102),(2353,p 0x16a5084202108)] ?_
  decide +kernel

theorem step264944 : Forces 13 101 13 [1,4,0,12,6,2,11,0,9,0,7,3] [] Required := by
  refine priced 9997 [(128,p 0xc98a499310714830a4144a083c618830c2),(641,p 0x64c524c9483894184a0a3c618830c2)] ?_
  decide +kernel

theorem step264945 : Forces 13 101 13 [1,4,0,0,6,2,11,12,9,0,7,3] [] Required := by
  refine priced 10000 [(476,p 0x64c5246290294714a3113c618830c2),(953,p 0xc94a48d1c318818c2),(952,p 0xa52818c6)] ?_
  decide +kernel

theorem step264946 : Forces 13 101 13 [1,4,0,0,6,2,11,0,9,12,7,3] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step177031 : Forces 13 101 12 [1,4,0,0,6,2,11,0,9,0,7,3] [] Required := by
  refine splitGap ?_ step264942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264943⟩, step264944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264945⟩, True.intro⟩, step264946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264947 : Forces 13 101 13 [1,4,0,0,6,2,0,11,9,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step354891 : Forces 13 101 14 [1,4,12,0,6,2,0,11,9,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354892 : Forces 13 101 14 [1,4,12,13,6,2,0,11,9,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x64c52462904c939841ca),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step406810 : Forces 13 101 15 [1,4,12,0,6,2,13,11,9,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406811 : Forces 13 101 15 [1,4,12,14,6,2,13,11,9,0,7,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step406812 : Forces 13 101 15 [1,4,12,0,6,2,13,11,9,14,7,3] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step354893 : Forces 13 101 14 [1,4,12,0,6,2,13,11,9,0,7,3] [] Required := by
  refine splitGap ?_ step406810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354894 : Forces 13 101 14 [1,4,12,0,6,2,0,11,9,13,7,3] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step264948 : Forces 13 101 13 [1,4,12,0,6,2,0,11,9,0,7,3] [] Required := by
  refine splitGap ?_ step354891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354892⟩, True.intro⟩, True.intro⟩, step354893⟩, True.intro⟩, True.intro⟩, step354894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264949 : Forces 13 101 13 [1,4,0,12,6,2,0,11,9,0,7,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step264950 : Forces 13 101 13 [1,4,0,0,6,2,12,11,9,0,7,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step354895 : Forces 13 101 14 [1,4,0,0,6,2,0,11,9,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step406813 : Forces 13 101 15 [1,4,13,0,6,2,0,11,9,12,7,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406814 : Forces 13 101 15 [1,4,13,14,6,2,0,11,9,12,7,3] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step406815 : Forces 13 101 15 [1,4,13,0,6,2,14,11,9,12,7,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step354896 : Forces 13 101 14 [1,4,13,0,6,2,0,11,9,12,7,3] [] Required := by
  refine splitGap ?_ step406813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406814⟩, True.intro⟩, True.intro⟩, step406815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354897 : Forces 13 101 14 [1,4,0,13,6,2,0,11,9,12,7,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step354898 : Forces 13 101 14 [1,4,0,0,6,2,13,11,9,12,7,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step264951 : Forces 13 101 13 [1,4,0,0,6,2,0,11,9,12,7,3] [] Required := by
  refine splitGap ?_ step354895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354896⟩, step354897⟩, True.intro⟩, True.intro⟩, step354898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177032 : Forces 13 101 12 [1,4,0,0,6,2,0,11,9,0,7,3] [] Required := by
  refine splitGap ?_ step264947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264948⟩, step264949⟩, True.intro⟩, True.intro⟩, step264950⟩, True.intro⟩, True.intro⟩, step264951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264952 : Forces 13 101 13 [1,4,0,0,6,2,0,0,9,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step354899 : Forces 13 101 14 [1,4,12,0,6,2,0,0,9,11,7,3] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step354900 : Forces 13 101 14 [1,4,12,13,6,2,0,0,9,11,7,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step354901 : Forces 13 101 14 [1,4,12,0,6,2,13,0,9,11,7,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step406816 : Forces 13 101 15 [1,4,12,0,6,2,0,13,9,11,7,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406817 : Forces 13 101 15 [1,4,12,14,6,2,0,13,9,11,7,3] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step406818 : Forces 13 101 15 [1,4,12,0,6,2,14,13,9,11,7,3] [] Required := by
  refine collision 6 8 8 11 27 ?_
  decide +kernel

theorem step354902 : Forces 13 101 14 [1,4,12,0,6,2,0,13,9,11,7,3] [] Required := by
  refine splitGap ?_ step406816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406817⟩, True.intro⟩, True.intro⟩, step406818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264953 : Forces 13 101 13 [1,4,12,0,6,2,0,0,9,11,7,3] [] Required := by
  refine splitGap ?_ step354899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354900⟩, True.intro⟩, True.intro⟩, step354901⟩, step354902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264954 : Forces 13 101 13 [1,4,0,12,6,2,0,0,9,11,7,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step264955 : Forces 13 101 13 [1,4,0,0,6,2,12,0,9,11,7,3] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step264956 : Forces 13 101 13 [1,4,0,0,6,2,0,12,9,11,7,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step177033 : Forces 13 101 12 [1,4,0,0,6,2,0,0,9,11,7,3] [] Required := by
  refine splitGap ?_ step264952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264953⟩, step264954⟩, True.intro⟩, True.intro⟩, step264955⟩, step264956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110118 : Forces 13 101 11 [1,4,0,0,6,2,0,0,9,0,7,3] [] Required := by
  refine splitGap ?_ step177028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177029⟩, step177030⟩, True.intro⟩, True.intro⟩, step177031⟩, step177032⟩, True.intro⟩, step177033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57845 : Forces 13 101 10 [1,4,0,0,6,2,0,0,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110118
  decide +kernel

theorem step177034 : Forces 13 101 12 [1,4,0,0,6,2,0,0,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step177035 : Forces 13 101 12 [1,4,11,0,6,2,0,0,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177036 : Forces 13 101 12 [1,4,0,11,6,2,0,0,0,9,7,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step177037 : Forces 13 101 12 [1,4,0,0,6,2,11,0,0,9,7,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step264957 : Forces 13 101 13 [1,4,0,0,6,2,0,11,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step264958 : Forces 13 101 13 [1,4,12,0,6,2,0,11,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step354903 : Forces 13 101 14 [1,4,0,12,6,2,0,11,0,9,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step354904 : Forces 13 101 14 [1,4,13,12,6,2,0,11,0,9,7,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step354905 : Forces 13 101 14 [1,4,0,12,6,2,13,11,0,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x2a4a501c318818c2)] ?_
  decide +kernel

theorem step406819 : Forces 13 101 15 [1,4,0,12,6,2,0,11,13,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step406820 : Forces 13 101 15 [1,4,14,12,6,2,0,11,13,9,7,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step406821 : Forces 13 101 15 [1,4,0,12,6,2,14,11,13,9,7,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step354906 : Forces 13 101 14 [1,4,0,12,6,2,0,11,13,9,7,3] [] Required := by
  refine splitGap ?_ step406819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264959 : Forces 13 101 13 [1,4,0,12,6,2,0,11,0,9,7,3] [] Required := by
  refine splitGap ?_ step354903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354905⟩, True.intro⟩, step354906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264960 : Forces 13 101 13 [1,4,0,0,6,2,12,11,0,9,7,3] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step354907 : Forces 13 101 14 [1,4,0,0,6,2,0,11,12,9,7,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step406822 : Forces 13 101 15 [1,4,13,0,6,2,0,11,12,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406823 : Forces 13 101 15 [1,4,13,14,6,2,0,11,12,9,7,3] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step406824 : Forces 13 101 15 [1,4,13,0,6,2,14,11,12,9,7,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step354908 : Forces 13 101 14 [1,4,13,0,6,2,0,11,12,9,7,3] [] Required := by
  refine splitGap ?_ step406822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406823⟩, True.intro⟩, True.intro⟩, step406824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354909 : Forces 13 101 14 [1,4,0,13,6,2,0,11,12,9,7,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step354910 : Forces 13 101 14 [1,4,0,0,6,2,13,11,12,9,7,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step264961 : Forces 13 101 13 [1,4,0,0,6,2,0,11,12,9,7,3] [] Required := by
  refine splitGap ?_ step354907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354908⟩, step354909⟩, True.intro⟩, True.intro⟩, step354910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177038 : Forces 13 101 12 [1,4,0,0,6,2,0,11,0,9,7,3] [] Required := by
  refine splitGap ?_ step264957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264958⟩, step264959⟩, True.intro⟩, True.intro⟩, step264960⟩, True.intro⟩, step264961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177039 : Forces 13 101 12 [1,4,0,0,6,2,0,0,11,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step110119 : Forces 13 101 11 [1,4,0,0,6,2,0,0,0,9,7,3] [] Required := by
  refine splitGap ?_ step177034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177035⟩, step177036⟩, True.intro⟩, True.intro⟩, step177037⟩, step177038⟩, step177039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57846 : Forces 13 101 10 [1,4,0,0,6,2,0,0,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step110119
  decide +kernel

theorem step26466 : Forces 13 101 9 [1,4,0,0,6,2,0,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step57840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57841⟩, step57842⟩, True.intro⟩, True.intro⟩, step57843⟩, step57844⟩, step57845⟩, step57846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12025 : Forces 13 101 8 [1,4,0,0,6,2,0,0,0,0,7,3] [] Required := by
  refine advance 4 6 ?_ step26466
  decide +kernel

theorem step5234 : Forces 13 101 7 [1,4,0,0,6,2,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step12018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12019⟩, step12020⟩, True.intro⟩, True.intro⟩, step12021⟩, step12022⟩, step12023⟩, step12024⟩, step12025⟩, True.intro⟩
  decide +kernel

end Pure13L101
