import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46241 : Forces 13 101 9 [3,1,0,0,6,5,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step46242 : Forces 13 101 9 [3,1,8,0,6,5,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step46243 : Forces 13 101 9 [3,1,0,8,6,5,0,0,0,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x32cb2a92730839441c834618830c2),(1,p 0x32caa890730739439c82c518820c2),(3,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step159227 : Forces 13 101 11 [3,1,0,0,6,5,8,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step159228 : Forces 13 101 11 [3,1,10,0,6,5,8,0,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step159229 : Forces 13 101 11 [3,1,0,10,6,5,8,0,0,0,7,2] [] Required := by
  refine priced 8 [(1,p 0xcb29928388418420a2c518820c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step159230 : Forces 13 101 11 [3,1,0,0,6,5,8,10,0,0,7,2] [] Required := by
  refine priced 9996 [(312,p 0x1964c4a0524e25261292913c718830c2),(1251,p 0x32a92940d1c318818c2),(624,p 0x32992940b1c318818c2),(1250,p 0x4a52)] ?_
  decide +kernel

theorem step339069 : Forces 13 101 13 [3,1,0,0,6,5,8,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step339070 : Forces 13 101 13 [3,1,12,0,6,5,8,0,10,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step339071 : Forces 13 101 13 [3,1,0,12,6,5,8,0,10,0,7,2] [] Required := by
  refine priced 11 [(1,p 0x64c524a928389418420a34618828c2),(3,p 0xa5284210),(1,p 0x5294)] ?_
  decide +kernel

theorem step430026 : Forces 13 101 15 [3,1,0,0,6,5,8,12,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step430027 : Forces 13 101 15 [3,1,14,0,6,5,8,12,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step430028 : Forces 13 101 15 [3,1,0,14,6,5,8,12,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step430029 : Forces 13 101 15 [3,1,0,0,6,5,8,12,10,14,7,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step398450 : Forces 13 101 14 [3,1,0,0,6,5,8,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step430026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430027⟩, step430028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339072 : Forces 13 101 13 [3,1,0,0,6,5,8,12,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step398450
  decide +kernel

theorem step339073 : Forces 13 101 13 [3,1,0,0,6,5,8,0,10,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step243271 : Forces 13 101 12 [3,1,0,0,6,5,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step339069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339070⟩, step339071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339072⟩, True.intro⟩, step339073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159231 : Forces 13 101 11 [3,1,0,0,6,5,8,0,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step243271
  decide +kernel

theorem step159232 : Forces 13 101 11 [3,1,0,0,6,5,8,0,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step94873 : Forces 13 101 10 [3,1,0,0,6,5,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step159227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159228⟩, step159229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159230⟩, step159231⟩, step159232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46244 : Forces 13 101 9 [3,1,0,0,6,5,8,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94873
  decide +kernel

theorem step159233 : Forces 13 101 11 [3,1,0,0,6,5,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step159234 : Forces 13 101 11 [3,1,10,0,6,5,0,8,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step159235 : Forces 13 101 11 [3,1,0,10,6,5,0,8,0,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x1964c4a0b92730939441c834618830c2),(416,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step159236 : Forces 13 101 11 [3,1,0,0,6,5,10,8,0,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x32a92940d1c318818c2),(833,p 0x32992940b1c318818c2),(834,p 0x4a52)] ?_
  decide +kernel

theorem step339074 : Forces 13 101 13 [3,1,0,0,6,5,0,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step430030 : Forces 13 101 15 [3,1,12,0,6,5,0,8,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step430031 : Forces 13 101 15 [3,1,12,14,6,5,0,8,10,0,7,2] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730839439c8),(834,p 0x314a2239cc)] ?_
  decide +kernel

theorem step443566 : Forces 13 101 16 [3,1,12,0,6,5,14,8,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443567 : Forces 13 101 16 [3,1,12,15,6,5,14,8,10,0,7,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step443568 : Forces 13 101 16 [3,1,12,0,6,5,14,8,10,15,7,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step430032 : Forces 13 101 15 [3,1,12,0,6,5,14,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step443566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443569 : Forces 13 101 16 [3,1,12,0,6,5,0,8,10,14,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step443570 : Forces 13 101 16 [3,1,12,15,6,5,0,8,10,14,7,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step443571 : Forces 13 101 16 [3,1,12,0,6,5,15,8,10,14,7,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step430033 : Forces 13 101 15 [3,1,12,0,6,5,0,8,10,14,7,2] [] Required := by
  refine splitGap ?_ step443569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443570⟩, True.intro⟩, True.intro⟩, step443571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398451 : Forces 13 101 14 [3,1,12,0,6,5,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step430030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430031⟩, True.intro⟩, True.intro⟩, step430032⟩, True.intro⟩, True.intro⟩, step430033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339075 : Forces 13 101 13 [3,1,12,0,6,5,0,8,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step398451
  decide +kernel

theorem step339076 : Forces 13 101 13 [3,1,0,12,6,5,0,8,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step398452 : Forces 13 101 14 [3,1,0,0,6,5,12,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398453 : Forces 13 101 14 [3,1,13,0,6,5,12,8,10,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step398454 : Forces 13 101 14 [3,1,0,13,6,5,12,8,10,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step398455 : Forces 13 101 14 [3,1,0,0,6,5,12,8,10,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step339077 : Forces 13 101 13 [3,1,0,0,6,5,12,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step398452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398453⟩, step398454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398456 : Forces 13 101 14 [3,1,0,0,6,5,0,8,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step443572 : Forces 13 101 16 [3,1,13,0,6,5,0,8,10,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step443573 : Forces 13 101 16 [3,1,13,15,6,5,0,8,10,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step448991 : Forces 13 101 17 [3,1,13,0,6,5,15,8,10,12,7,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step448992 : Forces 13 101 17 [3,1,13,16,6,5,15,8,10,12,7,2] [] Required := by
  refine collision 2 4 8 11 29 ?_
  decide +kernel

theorem step443574 : Forces 13 101 16 [3,1,13,0,6,5,15,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step448991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430034 : Forces 13 101 15 [3,1,13,0,6,5,0,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step443572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443573⟩, True.intro⟩, True.intro⟩, step443574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398457 : Forces 13 101 14 [3,1,13,0,6,5,0,8,10,12,7,2] [] Required := by
  refine advance 1 3 ?_ step430034
  decide +kernel

theorem step398458 : Forces 13 101 14 [3,1,0,13,6,5,0,8,10,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step398459 : Forces 13 101 14 [3,1,0,0,6,5,13,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step339078 : Forces 13 101 13 [3,1,0,0,6,5,0,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step398456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398457⟩, step398458⟩, True.intro⟩, True.intro⟩, step398459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243272 : Forces 13 101 12 [3,1,0,0,6,5,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step339074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339075⟩, step339076⟩, True.intro⟩, True.intro⟩, step339077⟩, True.intro⟩, True.intro⟩, step339078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159237 : Forces 13 101 11 [3,1,0,0,6,5,0,8,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step243272
  decide +kernel

theorem step339079 : Forces 13 101 13 [3,1,0,0,6,5,0,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step339080 : Forces 13 101 13 [3,1,12,0,6,5,0,8,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step398460 : Forces 13 101 14 [3,1,0,12,6,5,0,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step398461 : Forces 13 101 14 [3,1,13,12,6,5,0,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398462 : Forces 13 101 14 [3,1,0,12,6,5,13,8,0,10,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step398463 : Forces 13 101 14 [3,1,0,12,6,5,0,8,13,10,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step339081 : Forces 13 101 13 [3,1,0,12,6,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step398460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398462⟩, True.intro⟩, step398463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339082 : Forces 13 101 13 [3,1,0,0,6,5,12,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step398464 : Forces 13 101 14 [3,1,0,0,6,5,0,8,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step398465 : Forces 13 101 14 [3,1,13,0,6,5,0,8,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398466 : Forces 13 101 14 [3,1,0,13,6,5,0,8,12,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step430035 : Forces 13 101 15 [3,1,0,0,6,5,13,8,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step430036 : Forces 13 101 15 [3,1,14,0,6,5,13,8,12,10,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step430037 : Forces 13 101 15 [3,1,0,14,6,5,13,8,12,10,7,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step398467 : Forces 13 101 14 [3,1,0,0,6,5,13,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step430035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430036⟩, step430037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339083 : Forces 13 101 13 [3,1,0,0,6,5,0,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step398464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398465⟩, step398466⟩, True.intro⟩, True.intro⟩, step398467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243273 : Forces 13 101 12 [3,1,0,0,6,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step339079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339080⟩, step339081⟩, True.intro⟩, True.intro⟩, step339082⟩, True.intro⟩, step339083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159238 : Forces 13 101 11 [3,1,0,0,6,5,0,8,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step243273
  decide +kernel

theorem step94874 : Forces 13 101 10 [3,1,0,0,6,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step159233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159234⟩, step159235⟩, True.intro⟩, True.intro⟩, step159236⟩, True.intro⟩, step159237⟩, step159238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46245 : Forces 13 101 9 [3,1,0,0,6,5,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94874
  decide +kernel

theorem step159239 : Forces 13 101 11 [3,1,0,0,6,5,0,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step159240 : Forces 13 101 11 [3,1,10,0,6,5,0,0,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step339084 : Forces 13 101 13 [3,1,0,10,6,5,0,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step339085 : Forces 13 101 13 [3,1,12,10,6,5,0,0,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step339086 : Forces 13 101 13 [3,1,0,10,6,5,12,0,8,0,7,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a4992907128309414420834618830c2),(208,p 0x64c524b928389418420a34618830c2)] ?_
  decide +kernel

theorem step339087 : Forces 13 101 13 [3,1,0,10,6,5,0,12,8,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520992730839439c834618830c2),(2500,p 0xa52839ce)] ?_
  decide +kernel

theorem step339088 : Forces 13 101 13 [3,1,0,10,6,5,0,0,8,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step243274 : Forces 13 101 12 [3,1,0,10,6,5,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step339084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339086⟩, step339087⟩, True.intro⟩, step339088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159241 : Forces 13 101 11 [3,1,0,10,6,5,0,0,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step243274
  decide +kernel

theorem step339089 : Forces 13 101 13 [3,1,0,0,6,5,10,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step339090 : Forces 13 101 13 [3,1,12,0,6,5,10,0,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step398468 : Forces 13 101 14 [3,1,0,12,6,5,10,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398469 : Forces 13 101 14 [3,1,13,12,6,5,10,0,8,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step398470 : Forces 13 101 14 [3,1,0,12,6,5,10,13,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step398471 : Forces 13 101 14 [3,1,0,12,6,5,10,0,8,13,7,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step339091 : Forces 13 101 13 [3,1,0,12,6,5,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step398468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398470⟩, True.intro⟩, step398471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398472 : Forces 13 101 14 [3,1,0,0,6,5,10,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398473 : Forces 13 101 14 [3,1,13,0,6,5,10,12,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step430038 : Forces 13 101 15 [3,1,0,13,6,5,10,12,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430039 : Forces 13 101 15 [3,1,14,13,6,5,10,12,8,0,7,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step430040 : Forces 13 101 15 [3,1,0,13,6,5,10,12,8,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step398474 : Forces 13 101 14 [3,1,0,13,6,5,10,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step430038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398475 : Forces 13 101 14 [3,1,0,0,6,5,10,12,8,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step339092 : Forces 13 101 13 [3,1,0,0,6,5,10,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step398472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398473⟩, step398474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339093 : Forces 13 101 13 [3,1,0,0,6,5,10,0,8,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step243275 : Forces 13 101 12 [3,1,0,0,6,5,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step339089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339090⟩, step339091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339092⟩, True.intro⟩, step339093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159242 : Forces 13 101 11 [3,1,0,0,6,5,10,0,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step243275
  decide +kernel

theorem step339094 : Forces 13 101 13 [3,1,0,0,6,5,0,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step430041 : Forces 13 101 15 [3,1,12,0,6,5,0,10,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step430042 : Forces 13 101 15 [3,1,12,14,6,5,0,10,8,0,7,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step443575 : Forces 13 101 16 [3,1,12,0,6,5,14,10,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443576 : Forces 13 101 16 [3,1,12,15,6,5,14,10,8,0,7,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step443577 : Forces 13 101 16 [3,1,12,0,6,5,14,10,8,15,7,2] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step430043 : Forces 13 101 15 [3,1,12,0,6,5,14,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step443575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443578 : Forces 13 101 16 [3,1,12,0,6,5,0,10,8,14,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step443579 : Forces 13 101 16 [3,1,12,15,6,5,0,10,8,14,7,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step450461 : Forces 13 101 18 [3,1,12,0,6,5,15,10,8,14,7,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450462 : Forces 13 101 18 [3,1,12,17,6,5,15,10,8,14,7,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step448993 : Forces 13 101 17 [3,1,12,0,6,5,15,10,8,14,7,2] [] Required := by
  refine splitGap ?_ step450461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443580 : Forces 13 101 16 [3,1,12,0,6,5,15,10,8,14,7,2] [] Required := by
  refine advance 0 3 ?_ step448993
  decide +kernel

theorem step430044 : Forces 13 101 15 [3,1,12,0,6,5,0,10,8,14,7,2] [] Required := by
  refine splitGap ?_ step443578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443579⟩, True.intro⟩, True.intro⟩, step443580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398476 : Forces 13 101 14 [3,1,12,0,6,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step430041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430042⟩, True.intro⟩, True.intro⟩, step430043⟩, True.intro⟩, True.intro⟩, step430044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339095 : Forces 13 101 13 [3,1,12,0,6,5,0,10,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step398476
  decide +kernel

theorem step339096 : Forces 13 101 13 [3,1,0,12,6,5,0,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step398477 : Forces 13 101 14 [3,1,0,0,6,5,12,10,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398478 : Forces 13 101 14 [3,1,13,0,6,5,12,10,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step398479 : Forces 13 101 14 [3,1,0,13,6,5,12,10,8,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step398480 : Forces 13 101 14 [3,1,0,0,6,5,12,10,8,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step339097 : Forces 13 101 13 [3,1,0,0,6,5,12,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step398477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398478⟩, step398479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398481 : Forces 13 101 14 [3,1,0,0,6,5,0,10,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step443581 : Forces 13 101 16 [3,1,13,0,6,5,0,10,8,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step443582 : Forces 13 101 16 [3,1,13,15,6,5,0,10,8,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step443583 : Forces 13 101 16 [3,1,13,0,6,5,15,10,8,12,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step430045 : Forces 13 101 15 [3,1,13,0,6,5,0,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step443581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443582⟩, True.intro⟩, True.intro⟩, step443583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398482 : Forces 13 101 14 [3,1,13,0,6,5,0,10,8,12,7,2] [] Required := by
  refine advance 1 3 ?_ step430045
  decide +kernel

theorem step398483 : Forces 13 101 14 [3,1,0,13,6,5,0,10,8,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step398484 : Forces 13 101 14 [3,1,0,0,6,5,13,10,8,12,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step339098 : Forces 13 101 13 [3,1,0,0,6,5,0,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step398481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398482⟩, step398483⟩, True.intro⟩, True.intro⟩, step398484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243276 : Forces 13 101 12 [3,1,0,0,6,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step339094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339095⟩, step339096⟩, True.intro⟩, True.intro⟩, step339097⟩, True.intro⟩, True.intro⟩, step339098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159243 : Forces 13 101 11 [3,1,0,0,6,5,0,10,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step243276
  decide +kernel

theorem step339099 : Forces 13 101 13 [3,1,0,0,6,5,0,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step339100 : Forces 13 101 13 [3,1,12,0,6,5,0,0,8,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x113c73982908)] ?_
  decide +kernel

theorem step339101 : Forces 13 101 13 [3,1,0,12,6,5,0,0,8,10,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step339102 : Forces 13 101 13 [3,1,0,0,6,5,12,0,8,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step398485 : Forces 13 101 14 [3,1,0,0,6,5,0,12,8,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step398486 : Forces 13 101 14 [3,1,13,0,6,5,0,12,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398487 : Forces 13 101 14 [3,1,0,13,6,5,0,12,8,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step398488 : Forces 13 101 14 [3,1,0,0,6,5,13,12,8,10,7,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step339103 : Forces 13 101 13 [3,1,0,0,6,5,0,12,8,10,7,2] [] Required := by
  refine splitGap ?_ step398485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398486⟩, step398487⟩, True.intro⟩, True.intro⟩, step398488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243277 : Forces 13 101 12 [3,1,0,0,6,5,0,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step339099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339100⟩, step339101⟩, True.intro⟩, True.intro⟩, step339102⟩, step339103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159244 : Forces 13 101 11 [3,1,0,0,6,5,0,0,8,10,7,2] [] Required := by
  refine advance 4 6 ?_ step243277
  decide +kernel

theorem step94875 : Forces 13 101 10 [3,1,0,0,6,5,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step159239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159240⟩, step159241⟩, True.intro⟩, True.intro⟩, step159242⟩, step159243⟩, True.intro⟩, step159244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46246 : Forces 13 101 9 [3,1,0,0,6,5,0,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94875
  decide +kernel

theorem step159245 : Forces 13 101 11 [3,1,0,0,6,5,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step159246 : Forces 13 101 11 [3,1,10,0,6,5,0,0,0,8,7,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step339104 : Forces 13 101 13 [3,1,0,10,6,5,0,0,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step339105 : Forces 13 101 13 [3,1,12,10,6,5,0,0,0,8,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step339106 : Forces 13 101 13 [3,1,0,10,6,5,12,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step398489 : Forces 13 101 14 [3,1,0,10,6,5,0,12,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step398490 : Forces 13 101 14 [3,1,13,10,6,5,0,12,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430046 : Forces 13 101 15 [3,1,0,10,6,5,13,12,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430047 : Forces 13 101 15 [3,1,14,10,6,5,13,12,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430048 : Forces 13 101 15 [3,1,0,10,6,5,13,12,14,8,7,2] [] Required := by
  refine collision 3 7 7 10 34 ?_
  decide +kernel

theorem step398491 : Forces 13 101 14 [3,1,0,10,6,5,13,12,0,8,7,2] [] Required := by
  refine splitGap ?_ step430046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398492 : Forces 13 101 14 [3,1,0,10,6,5,0,12,13,8,7,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step339107 : Forces 13 101 13 [3,1,0,10,6,5,0,12,0,8,7,2] [] Required := by
  refine splitGap ?_ step398489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398491⟩, True.intro⟩, step398492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339108 : Forces 13 101 13 [3,1,0,10,6,5,0,0,12,8,7,2] [] Required := by
  refine priced 2 [(1,p 0x44f1ce60e18c4)] ?_
  decide +kernel

theorem step243278 : Forces 13 101 12 [3,1,0,10,6,5,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step339104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339106⟩, step339107⟩, step339108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159247 : Forces 13 101 11 [3,1,0,10,6,5,0,0,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step243278
  decide +kernel

theorem step159248 : Forces 13 101 11 [3,1,0,0,6,5,10,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step339109 : Forces 13 101 13 [3,1,0,0,6,5,0,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step339110 : Forces 13 101 13 [3,1,12,0,6,5,0,10,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step398493 : Forces 13 101 14 [3,1,0,12,6,5,0,10,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step398494 : Forces 13 101 14 [3,1,13,12,6,5,0,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398495 : Forces 13 101 14 [3,1,0,12,6,5,13,10,0,8,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step398496 : Forces 13 101 14 [3,1,0,12,6,5,0,10,13,8,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step339111 : Forces 13 101 13 [3,1,0,12,6,5,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step398493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398495⟩, True.intro⟩, step398496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339112 : Forces 13 101 13 [3,1,0,0,6,5,12,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step398497 : Forces 13 101 14 [3,1,0,0,6,5,0,10,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step398498 : Forces 13 101 14 [3,1,13,0,6,5,0,10,12,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430049 : Forces 13 101 15 [3,1,0,13,6,5,0,10,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step430050 : Forces 13 101 15 [3,1,14,13,6,5,0,10,12,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430051 : Forces 13 101 15 [3,1,0,13,6,5,14,10,12,8,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step398499 : Forces 13 101 14 [3,1,0,13,6,5,0,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step430049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430052 : Forces 13 101 15 [3,1,0,0,6,5,13,10,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step430053 : Forces 13 101 15 [3,1,14,0,6,5,13,10,12,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430054 : Forces 13 101 15 [3,1,0,14,6,5,13,10,12,8,7,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step398500 : Forces 13 101 14 [3,1,0,0,6,5,13,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step430052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430053⟩, step430054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339113 : Forces 13 101 13 [3,1,0,0,6,5,0,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step398497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398498⟩, step398499⟩, True.intro⟩, True.intro⟩, step398500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243279 : Forces 13 101 12 [3,1,0,0,6,5,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step339109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339110⟩, step339111⟩, True.intro⟩, True.intro⟩, step339112⟩, True.intro⟩, step339113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159249 : Forces 13 101 11 [3,1,0,0,6,5,0,10,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step243279
  decide +kernel

theorem step159250 : Forces 13 101 11 [3,1,0,0,6,5,0,0,10,8,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2),(1667,p 0x4210)] ?_
  decide +kernel

theorem step94876 : Forces 13 101 10 [3,1,0,0,6,5,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step159245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159246⟩, step159247⟩, True.intro⟩, True.intro⟩, step159248⟩, step159249⟩, step159250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46247 : Forces 13 101 9 [3,1,0,0,6,5,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step94876
  decide +kernel

theorem step20306 : Forces 13 101 8 [3,1,0,0,6,5,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step46241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46242⟩, step46243⟩, True.intro⟩, True.intro⟩, step46244⟩, step46245⟩, step46246⟩, step46247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20307 : Forces 13 101 8 [3,1,0,0,0,5,6,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step20308 : Forces 13 101 8 [3,1,7,0,0,5,6,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step46248 : Forces 13 101 9 [3,1,0,7,0,5,6,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step46249 : Forces 13 101 9 [3,1,8,7,0,5,6,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x196594c941c420c3c52902946),(1,p 0x196554c941c420c3c52902946)] ?_
  decide +kernel

theorem step46250 : Forces 13 101 9 [3,1,0,7,8,5,6,0,0,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0x659659290714830941442083c718838c2),(834,p 0x196594c941c420c24418820c2),(1166,p 0x64a5284210)] ?_
  decide +kernel

theorem step46251 : Forces 13 101 9 [3,1,0,7,0,5,6,8,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x65964a4a04a4e252622394824418820c2),(834,p 0x32caa4a5025271e314824418820c2),(833,p 0x325294)] ?_
  decide +kernel

theorem step46252 : Forces 13 101 9 [3,1,0,7,0,5,6,0,8,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step94877 : Forces 13 101 10 [3,1,0,7,0,5,6,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step94878 : Forces 13 101 10 [3,1,9,7,0,5,6,0,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step94879 : Forces 13 101 10 [3,1,0,7,9,5,6,0,0,8,0,2] [] Required := by
  refine priced 33 [(1,p 0x3262d46592907148308414420834618828c2),(2,p 0x19316a32a928388418420a2c518820c2),(1,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step159251 : Forces 13 101 11 [3,1,0,7,0,5,6,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159252 : Forces 13 101 11 [3,1,10,7,0,5,6,9,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step159253 : Forces 13 101 11 [3,1,0,7,10,5,6,9,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step159254 : Forces 13 101 11 [3,1,0,7,0,5,6,9,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step159255 : Forces 13 101 11 [3,1,0,7,0,5,6,9,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step94880 : Forces 13 101 10 [3,1,0,7,0,5,6,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step159251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159252⟩, True.intro⟩, step159253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159254⟩, True.intro⟩, step159255⟩, True.intro⟩
  decide +kernel

theorem step94881 : Forces 13 101 10 [3,1,0,7,0,5,6,0,9,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step94882 : Forces 13 101 10 [3,1,0,7,0,5,6,0,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46253 : Forces 13 101 9 [3,1,0,7,0,5,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step94877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94878⟩, True.intro⟩, step94879⟩, True.intro⟩, True.intro⟩, step94880⟩, step94881⟩, True.intro⟩, step94882⟩, True.intro⟩
  decide +kernel

theorem step94883 : Forces 13 101 10 [3,1,0,7,0,5,6,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step94884 : Forces 13 101 10 [3,1,9,7,0,5,6,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94885 : Forces 13 101 10 [3,1,0,7,9,5,6,0,0,0,8,2] [] Required := by
  refine priced 10002 [(556,p 0x196552507128308414420834618830c2),(555,p 0x6594c941c420c24418820c2),(2222,p 0xaa64210)] ?_
  decide +kernel

theorem step339114 : Forces 13 101 13 [3,1,0,7,0,5,6,9,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step339115 : Forces 13 101 13 [3,1,12,7,0,5,6,9,0,0,8,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step339116 : Forces 13 101 13 [3,1,0,7,12,5,6,9,0,0,8,2] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a483c718838c2),(625,p 0x195494a04a4e24418820c2)] ?_
  decide +kernel

theorem step339117 : Forces 13 101 13 [3,1,0,7,0,5,6,9,12,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step339118 : Forces 13 101 13 [3,1,0,7,0,5,6,9,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step243280 : Forces 13 101 12 [3,1,0,7,0,5,6,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step339114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339115⟩, True.intro⟩, step339116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339117⟩, step339118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159256 : Forces 13 101 11 [3,1,0,7,0,5,6,9,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step243280
  decide +kernel

theorem step94886 : Forces 13 101 10 [3,1,0,7,0,5,6,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159256
  decide +kernel

theorem step94887 : Forces 13 101 10 [3,1,0,7,0,5,6,0,9,0,8,2] [] Required := by
  refine priced 10002 [(667,p 0x1931492a4a0e25061e394824418820c2),(333,p 0x193149264a0e25061e394824418820c2),(333,p 0x193149264a0e21061e394824418820c2),(334,p 0x192949264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step339119 : Forces 13 101 13 [3,1,0,7,0,5,6,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step339120 : Forces 13 101 13 [3,1,12,7,0,5,6,0,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step339121 : Forces 13 101 13 [3,1,0,7,12,5,6,0,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step398501 : Forces 13 101 14 [3,1,0,7,0,5,6,12,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step398502 : Forces 13 101 14 [3,1,13,7,0,5,6,12,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398503 : Forces 13 101 14 [3,1,0,7,13,5,6,12,0,9,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step430055 : Forces 13 101 15 [3,1,0,7,0,5,6,12,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430056 : Forces 13 101 15 [3,1,14,7,0,5,6,12,13,9,8,2] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step430057 : Forces 13 101 15 [3,1,0,7,14,5,6,12,13,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step398504 : Forces 13 101 14 [3,1,0,7,0,5,6,12,13,9,8,2] [] Required := by
  refine splitGap ?_ step430055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430056⟩, True.intro⟩, step430057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339122 : Forces 13 101 13 [3,1,0,7,0,5,6,12,0,9,8,2] [] Required := by
  refine splitGap ?_ step398501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398502⟩, True.intro⟩, step398503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339123 : Forces 13 101 13 [3,1,0,7,0,5,6,0,12,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step243281 : Forces 13 101 12 [3,1,0,7,0,5,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step339119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339120⟩, True.intro⟩, step339121⟩, True.intro⟩, True.intro⟩, step339122⟩, step339123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159257 : Forces 13 101 11 [3,1,0,7,0,5,6,0,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step243281
  decide +kernel

theorem step94888 : Forces 13 101 10 [3,1,0,7,0,5,6,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step159257
  decide +kernel

theorem step46254 : Forces 13 101 9 [3,1,0,7,0,5,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step94883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94884⟩, True.intro⟩, step94885⟩, True.intro⟩, True.intro⟩, step94886⟩, step94887⟩, step94888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20309 : Forces 13 101 8 [3,1,0,7,0,5,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step46248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46249⟩, True.intro⟩, step46250⟩, True.intro⟩, True.intro⟩, step46251⟩, step46252⟩, step46253⟩, step46254⟩, True.intro⟩
  decide +kernel

end Pure13L101
