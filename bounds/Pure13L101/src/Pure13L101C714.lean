import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65880 : Forces 13 101 10 [1,6,0,0,0,0,4,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step120986 : Forces 13 101 11 [1,6,9,0,0,0,4,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step192863 : Forces 13 101 12 [1,6,9,10,0,0,4,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step364437 : Forces 13 101 14 [1,6,9,10,11,0,4,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364438 : Forces 13 101 14 [1,6,9,10,11,13,4,8,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step364439 : Forces 13 101 14 [1,6,9,10,11,0,4,8,13,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step364440 : Forces 13 101 14 [1,6,9,10,11,0,4,8,0,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step281228 : Forces 13 101 13 [1,6,9,10,11,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step364437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364438⟩, True.intro⟩, True.intro⟩, step364439⟩, step364440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192864 : Forces 13 101 12 [1,6,9,10,11,0,4,8,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281228
  decide +kernel

theorem step192865 : Forces 13 101 12 [1,6,9,10,0,11,4,8,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step192866 : Forces 13 101 12 [1,6,9,10,0,0,4,8,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step192867 : Forces 13 101 12 [1,6,9,10,0,0,4,8,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120987 : Forces 13 101 11 [1,6,9,10,0,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step192863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192864⟩, step192865⟩, True.intro⟩, True.intro⟩, step192866⟩, step192867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192868 : Forces 13 101 12 [1,6,9,0,10,0,4,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step364441 : Forces 13 101 14 [1,6,9,11,10,0,4,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364442 : Forces 13 101 14 [1,6,9,11,10,13,4,8,0,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step364443 : Forces 13 101 14 [1,6,9,11,10,0,4,8,13,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step364444 : Forces 13 101 14 [1,6,9,11,10,0,4,8,0,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step281229 : Forces 13 101 13 [1,6,9,11,10,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step364441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364442⟩, True.intro⟩, True.intro⟩, step364443⟩, step364444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192869 : Forces 13 101 12 [1,6,9,11,10,0,4,8,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281229
  decide +kernel

theorem step192870 : Forces 13 101 12 [1,6,9,0,10,11,4,8,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step364445 : Forces 13 101 14 [1,6,9,0,10,0,4,8,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step364446 : Forces 13 101 14 [1,6,9,13,10,0,4,8,11,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step364447 : Forces 13 101 14 [1,6,9,0,10,13,4,8,11,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step364448 : Forces 13 101 14 [1,6,9,0,10,0,4,8,11,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step281230 : Forces 13 101 13 [1,6,9,0,10,0,4,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step364445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364446⟩, True.intro⟩, step364447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192871 : Forces 13 101 12 [1,6,9,0,10,0,4,8,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281230
  decide +kernel

theorem step192872 : Forces 13 101 12 [1,6,9,0,10,0,4,8,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120988 : Forces 13 101 11 [1,6,9,0,10,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step192868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192869⟩, True.intro⟩, step192870⟩, True.intro⟩, True.intro⟩, step192871⟩, step192872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120989 : Forces 13 101 11 [1,6,9,0,0,10,4,8,0,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x172529162108),(1,p 0x2529162108)] ?_
  decide +kernel

theorem step192873 : Forces 13 101 12 [1,6,9,0,0,0,4,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step364449 : Forces 13 101 14 [1,6,9,11,0,0,4,8,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step411848 : Forces 13 101 15 [1,6,9,11,13,0,4,8,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step411849 : Forces 13 101 15 [1,6,9,11,13,14,4,8,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step411850 : Forces 13 101 15 [1,6,9,11,13,0,4,8,10,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step364450 : Forces 13 101 14 [1,6,9,11,13,0,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step411848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411851 : Forces 13 101 15 [1,6,9,11,0,13,4,8,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step411852 : Forces 13 101 15 [1,6,9,11,14,13,4,8,10,0,2,3] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step411853 : Forces 13 101 15 [1,6,9,11,0,13,4,8,10,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step364451 : Forces 13 101 14 [1,6,9,11,0,13,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step411851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364452 : Forces 13 101 14 [1,6,9,11,0,0,4,8,10,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step281231 : Forces 13 101 13 [1,6,9,11,0,0,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step364449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364450⟩, step364451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192874 : Forces 13 101 12 [1,6,9,11,0,0,4,8,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281231
  decide +kernel

theorem step364453 : Forces 13 101 14 [1,6,9,0,11,0,4,8,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step364454 : Forces 13 101 14 [1,6,9,13,11,0,4,8,10,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step411854 : Forces 13 101 15 [1,6,9,0,11,13,4,8,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411855 : Forces 13 101 15 [1,6,9,14,11,13,4,8,10,0,2,3] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step411856 : Forces 13 101 15 [1,6,9,0,11,13,4,8,10,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step364455 : Forces 13 101 14 [1,6,9,0,11,13,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step411854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364456 : Forces 13 101 14 [1,6,9,0,11,0,4,8,10,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step281232 : Forces 13 101 13 [1,6,9,0,11,0,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step364453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364454⟩, True.intro⟩, step364455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192875 : Forces 13 101 12 [1,6,9,0,11,0,4,8,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281232
  decide +kernel

theorem step192876 : Forces 13 101 12 [1,6,9,0,0,11,4,8,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step192877 : Forces 13 101 12 [1,6,9,0,0,0,4,8,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120990 : Forces 13 101 11 [1,6,9,0,0,0,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step192873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192874⟩, step192875⟩, step192876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120991 : Forces 13 101 11 [1,6,9,0,0,0,4,8,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step65881 : Forces 13 101 10 [1,6,9,0,0,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step120986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120987⟩, step120988⟩, step120989⟩, True.intro⟩, True.intro⟩, step120990⟩, step120991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120992 : Forces 13 101 11 [1,6,0,9,0,0,4,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step192878 : Forces 13 101 12 [1,6,10,9,0,0,4,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step364457 : Forces 13 101 14 [1,6,10,9,11,0,4,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364458 : Forces 13 101 14 [1,6,10,9,11,13,4,8,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step364459 : Forces 13 101 14 [1,6,10,9,11,0,4,8,13,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step364460 : Forces 13 101 14 [1,6,10,9,11,0,4,8,0,13,2,3] [] Required := by
  refine priced 2 [(1,p 0x94a4398c),(1,p 0x4a52)] ?_
  decide +kernel

theorem step281233 : Forces 13 101 13 [1,6,10,9,11,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step364457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364458⟩, True.intro⟩, True.intro⟩, step364459⟩, step364460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192879 : Forces 13 101 12 [1,6,10,9,11,0,4,8,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281233
  decide +kernel

theorem step192880 : Forces 13 101 12 [1,6,10,9,0,11,4,8,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step192881 : Forces 13 101 12 [1,6,10,9,0,0,4,8,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step192882 : Forces 13 101 12 [1,6,10,9,0,0,4,8,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120993 : Forces 13 101 11 [1,6,10,9,0,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step192878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192879⟩, step192880⟩, True.intro⟩, True.intro⟩, step192881⟩, step192882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192883 : Forces 13 101 12 [1,6,0,9,10,0,4,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step364461 : Forces 13 101 14 [1,6,11,9,10,0,4,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364462 : Forces 13 101 14 [1,6,11,9,10,13,4,8,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step411857 : Forces 13 101 15 [1,6,11,9,10,0,4,8,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step411858 : Forces 13 101 15 [1,6,11,9,10,14,4,8,13,0,2,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step411859 : Forces 13 101 15 [1,6,11,9,10,0,4,8,13,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step364463 : Forces 13 101 14 [1,6,11,9,10,0,4,8,13,0,2,3] [] Required := by
  refine splitGap ?_ step411857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364464 : Forces 13 101 14 [1,6,11,9,10,0,4,8,0,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step281234 : Forces 13 101 13 [1,6,11,9,10,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step364461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364462⟩, True.intro⟩, True.intro⟩, step364463⟩, step364464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192884 : Forces 13 101 12 [1,6,11,9,10,0,4,8,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281234
  decide +kernel

theorem step364465 : Forces 13 101 14 [1,6,0,9,10,11,4,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step364466 : Forces 13 101 14 [1,6,13,9,10,11,4,8,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step364467 : Forces 13 101 14 [1,6,0,9,10,11,4,8,13,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step364468 : Forces 13 101 14 [1,6,0,9,10,11,4,8,0,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step281235 : Forces 13 101 13 [1,6,0,9,10,11,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step364465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364467⟩, step364468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192885 : Forces 13 101 12 [1,6,0,9,10,11,4,8,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281235
  decide +kernel

theorem step192886 : Forces 13 101 12 [1,6,0,9,10,0,4,8,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step411860 : Forces 13 101 15 [1,6,0,9,10,0,4,8,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435682 : Forces 13 101 16 [1,6,14,9,10,0,4,8,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435683 : Forces 13 101 16 [1,6,14,9,10,15,4,8,0,11,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step435684 : Forces 13 101 16 [1,6,14,9,10,0,4,8,15,11,2,3] [] Required := by
  refine collision 1 5 7 12 39 ?_
  decide +kernel

theorem step411861 : Forces 13 101 15 [1,6,14,9,10,0,4,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step435682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435683⟩, True.intro⟩, True.intro⟩, step435684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435685 : Forces 13 101 16 [1,6,0,9,10,14,4,8,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435686 : Forces 13 101 16 [1,6,15,9,10,14,4,8,0,11,2,3] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step435687 : Forces 13 101 16 [1,6,0,9,10,14,4,8,15,11,2,3] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step411862 : Forces 13 101 15 [1,6,0,9,10,14,4,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step435685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435688 : Forces 13 101 16 [1,6,0,9,10,0,4,8,14,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435689 : Forces 13 101 16 [1,6,15,9,10,0,4,8,14,11,2,3] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step435690 : Forces 13 101 16 [1,6,0,9,10,15,4,8,14,11,2,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step411863 : Forces 13 101 15 [1,6,0,9,10,0,4,8,14,11,2,3] [] Required := by
  refine splitGap ?_ step435688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435689⟩, True.intro⟩, True.intro⟩, step435690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364469 : Forces 13 101 14 [1,6,0,9,10,0,4,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step411860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411861⟩, True.intro⟩, True.intro⟩, step411862⟩, True.intro⟩, True.intro⟩, step411863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281236 : Forces 13 101 13 [1,6,0,9,10,0,4,8,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step364469
  decide +kernel

theorem step192887 : Forces 13 101 12 [1,6,0,9,10,0,4,8,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step281236
  decide +kernel

theorem step120994 : Forces 13 101 11 [1,6,0,9,10,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step192883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192884⟩, True.intro⟩, True.intro⟩, step192885⟩, True.intro⟩, True.intro⟩, step192886⟩, step192887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192888 : Forces 13 101 12 [1,6,0,9,0,10,4,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step364470 : Forces 13 101 14 [1,6,11,9,0,10,4,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step364471 : Forces 13 101 14 [1,6,11,9,13,10,4,8,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step435691 : Forces 13 101 16 [1,6,11,9,0,10,4,8,13,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step435692 : Forces 13 101 16 [1,6,11,9,15,10,4,8,13,0,2,3] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step435693 : Forces 13 101 16 [1,6,11,9,0,10,4,8,13,15,2,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step411864 : Forces 13 101 15 [1,6,11,9,0,10,4,8,13,0,2,3] [] Required := by
  refine splitGap ?_ step435691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364472 : Forces 13 101 14 [1,6,11,9,0,10,4,8,13,0,2,3] [] Required := by
  refine advance 5 7 ?_ step411864
  decide +kernel

theorem step364473 : Forces 13 101 14 [1,6,11,9,0,10,4,8,0,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step281237 : Forces 13 101 13 [1,6,11,9,0,10,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step364470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364472⟩, step364473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192889 : Forces 13 101 12 [1,6,11,9,0,10,4,8,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281237
  decide +kernel

theorem step364474 : Forces 13 101 14 [1,6,0,9,11,10,4,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step364475 : Forces 13 101 14 [1,6,13,9,11,10,4,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step364476 : Forces 13 101 14 [1,6,0,9,11,10,4,8,13,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step445700 : Forces 13 101 17 [1,6,0,9,11,10,4,8,0,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445701 : Forces 13 101 17 [1,6,16,9,11,10,4,8,0,13,2,3] [] Required := by
  refine collision 1 3 5 8 22 ?_
  decide +kernel

theorem step445702 : Forces 13 101 17 [1,6,0,9,11,10,4,8,16,13,2,3] [] Required := by
  refine collision 3 7 8 12 34 ?_
  decide +kernel

theorem step435694 : Forces 13 101 16 [1,6,0,9,11,10,4,8,0,13,2,3] [] Required := by
  refine splitGap ?_ step445700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411865 : Forces 13 101 15 [1,6,0,9,11,10,4,8,0,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435694
  decide +kernel

theorem step364477 : Forces 13 101 14 [1,6,0,9,11,10,4,8,0,13,2,3] [] Required := by
  refine advance 5 7 ?_ step411865
  decide +kernel

theorem step281238 : Forces 13 101 13 [1,6,0,9,11,10,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step364474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364476⟩, step364477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192890 : Forces 13 101 12 [1,6,0,9,11,10,4,8,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281238
  decide +kernel

theorem step364478 : Forces 13 101 14 [1,6,0,9,0,10,4,8,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364479 : Forces 13 101 14 [1,6,13,9,0,10,4,8,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step364480 : Forces 13 101 14 [1,6,0,9,13,10,4,8,11,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step364481 : Forces 13 101 14 [1,6,0,9,0,10,4,8,11,13,2,3] [] Required := by
  refine priced 10000 [(667,p 0x2239482c518828c2),(666,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step281239 : Forces 13 101 13 [1,6,0,9,0,10,4,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step364478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364479⟩, True.intro⟩, step364480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192891 : Forces 13 101 12 [1,6,0,9,0,10,4,8,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281239
  decide +kernel

theorem step192892 : Forces 13 101 12 [1,6,0,9,0,10,4,8,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step120995 : Forces 13 101 11 [1,6,0,9,0,10,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step192888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192889⟩, True.intro⟩, step192890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192891⟩, step192892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192893 : Forces 13 101 12 [1,6,0,9,0,0,4,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step192894 : Forces 13 101 12 [1,6,11,9,0,0,4,8,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step364482 : Forces 13 101 14 [1,6,0,9,11,0,4,8,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step364483 : Forces 13 101 14 [1,6,13,9,11,0,4,8,10,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step411866 : Forces 13 101 15 [1,6,0,9,11,13,4,8,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411867 : Forces 13 101 15 [1,6,14,9,11,13,4,8,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step411868 : Forces 13 101 15 [1,6,0,9,11,13,4,8,10,14,2,3] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step364484 : Forces 13 101 14 [1,6,0,9,11,13,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step411866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364485 : Forces 13 101 14 [1,6,0,9,11,0,4,8,10,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step281240 : Forces 13 101 13 [1,6,0,9,11,0,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step364482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364483⟩, True.intro⟩, True.intro⟩, step364484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192895 : Forces 13 101 12 [1,6,0,9,11,0,4,8,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281240
  decide +kernel

theorem step364486 : Forces 13 101 14 [1,6,0,9,0,11,4,8,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364487 : Forces 13 101 14 [1,6,13,9,0,11,4,8,10,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step364488 : Forces 13 101 14 [1,6,0,9,13,11,4,8,10,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step364489 : Forces 13 101 14 [1,6,0,9,0,11,4,8,10,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step281241 : Forces 13 101 13 [1,6,0,9,0,11,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step364486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364487⟩, True.intro⟩, step364488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192896 : Forces 13 101 12 [1,6,0,9,0,11,4,8,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281241
  decide +kernel

theorem step192897 : Forces 13 101 12 [1,6,0,9,0,0,4,8,10,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step120996 : Forces 13 101 11 [1,6,0,9,0,0,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step192893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192894⟩, True.intro⟩, step192895⟩, step192896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120997 : Forces 13 101 11 [1,6,0,9,0,0,4,8,0,10,2,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step65882 : Forces 13 101 10 [1,6,0,9,0,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step120992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120993⟩, True.intro⟩, step120994⟩, step120995⟩, True.intro⟩, True.intro⟩, step120996⟩, step120997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120998 : Forces 13 101 11 [1,6,0,0,9,0,4,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step192898 : Forces 13 101 12 [1,6,10,0,9,0,4,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step364490 : Forces 13 101 14 [1,6,10,11,9,0,4,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364491 : Forces 13 101 14 [1,6,10,11,9,13,4,8,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step364492 : Forces 13 101 14 [1,6,10,11,9,0,4,8,13,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step411869 : Forces 13 101 15 [1,6,10,11,9,0,4,8,0,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step411870 : Forces 13 101 15 [1,6,10,11,9,14,4,8,0,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step411871 : Forces 13 101 15 [1,6,10,11,9,0,4,8,14,13,2,3] [] Required := by
  refine collision 1 4 8 10 27 ?_
  decide +kernel

theorem step364493 : Forces 13 101 14 [1,6,10,11,9,0,4,8,0,13,2,3] [] Required := by
  refine splitGap ?_ step411869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411870⟩, True.intro⟩, True.intro⟩, step411871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281242 : Forces 13 101 13 [1,6,10,11,9,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step364490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364491⟩, True.intro⟩, True.intro⟩, step364492⟩, step364493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192899 : Forces 13 101 12 [1,6,10,11,9,0,4,8,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281242
  decide +kernel

theorem step192900 : Forces 13 101 12 [1,6,10,0,9,11,4,8,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step364494 : Forces 13 101 14 [1,6,10,0,9,0,4,8,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step364495 : Forces 13 101 14 [1,6,10,13,9,0,4,8,11,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step364496 : Forces 13 101 14 [1,6,10,0,9,13,4,8,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step364497 : Forces 13 101 14 [1,6,10,0,9,0,4,8,11,13,2,3] [] Required := by
  refine priced 11 [(1,p 0x4c831478a41852082902),(1,p 0x73182108)] ?_
  decide +kernel

theorem step281243 : Forces 13 101 13 [1,6,10,0,9,0,4,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step364494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364495⟩, True.intro⟩, step364496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192901 : Forces 13 101 12 [1,6,10,0,9,0,4,8,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281243
  decide +kernel

theorem step192902 : Forces 13 101 12 [1,6,10,0,9,0,4,8,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120999 : Forces 13 101 11 [1,6,10,0,9,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step192898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192899⟩, True.intro⟩, step192900⟩, True.intro⟩, True.intro⟩, step192901⟩, step192902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192903 : Forces 13 101 12 [1,6,0,10,9,0,4,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step364498 : Forces 13 101 14 [1,6,11,10,9,0,4,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364499 : Forces 13 101 14 [1,6,11,10,9,13,4,8,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step364500 : Forces 13 101 14 [1,6,11,10,9,0,4,8,13,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step364501 : Forces 13 101 14 [1,6,11,10,9,0,4,8,0,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step281244 : Forces 13 101 13 [1,6,11,10,9,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step364498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364499⟩, True.intro⟩, True.intro⟩, step364500⟩, step364501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192904 : Forces 13 101 12 [1,6,11,10,9,0,4,8,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281244
  decide +kernel

theorem step364502 : Forces 13 101 14 [1,6,0,10,9,11,4,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step364503 : Forces 13 101 14 [1,6,13,10,9,11,4,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step411872 : Forces 13 101 15 [1,6,0,10,9,11,4,8,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411873 : Forces 13 101 15 [1,6,14,10,9,11,4,8,13,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step411874 : Forces 13 101 15 [1,6,0,10,9,11,4,8,13,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step364504 : Forces 13 101 14 [1,6,0,10,9,11,4,8,13,0,2,3] [] Required := by
  refine splitGap ?_ step411872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364505 : Forces 13 101 14 [1,6,0,10,9,11,4,8,0,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step281245 : Forces 13 101 13 [1,6,0,10,9,11,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step364502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364504⟩, step364505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192905 : Forces 13 101 12 [1,6,0,10,9,11,4,8,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281245
  decide +kernel

theorem step192906 : Forces 13 101 12 [1,6,0,10,9,0,4,8,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step411875 : Forces 13 101 15 [1,6,0,10,9,0,4,8,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435695 : Forces 13 101 16 [1,6,14,10,9,0,4,8,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435696 : Forces 13 101 16 [1,6,14,10,9,15,4,8,0,11,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step435697 : Forces 13 101 16 [1,6,14,10,9,0,4,8,15,11,2,3] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step411876 : Forces 13 101 15 [1,6,14,10,9,0,4,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step435695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435696⟩, True.intro⟩, True.intro⟩, step435697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435698 : Forces 13 101 16 [1,6,0,10,9,14,4,8,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449554 : Forces 13 101 18 [1,6,15,10,9,14,4,8,0,11,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449555 : Forces 13 101 18 [1,6,15,10,9,14,4,8,17,11,2,3] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step445703 : Forces 13 101 17 [1,6,15,10,9,14,4,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step449554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435699 : Forces 13 101 16 [1,6,15,10,9,14,4,8,0,11,2,3] [] Required := by
  refine advance 9 12 ?_ step445703
  decide +kernel

theorem step435700 : Forces 13 101 16 [1,6,0,10,9,14,4,8,15,11,2,3] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step411877 : Forces 13 101 15 [1,6,0,10,9,14,4,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step435698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435701 : Forces 13 101 16 [1,6,0,10,9,0,4,8,14,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435702 : Forces 13 101 16 [1,6,15,10,9,0,4,8,14,11,2,3] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step435703 : Forces 13 101 16 [1,6,0,10,9,15,4,8,14,11,2,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step411878 : Forces 13 101 15 [1,6,0,10,9,0,4,8,14,11,2,3] [] Required := by
  refine splitGap ?_ step435701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435702⟩, True.intro⟩, True.intro⟩, step435703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364506 : Forces 13 101 14 [1,6,0,10,9,0,4,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step411875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411876⟩, True.intro⟩, True.intro⟩, step411877⟩, True.intro⟩, True.intro⟩, step411878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281246 : Forces 13 101 13 [1,6,0,10,9,0,4,8,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step364506
  decide +kernel

theorem step192907 : Forces 13 101 12 [1,6,0,10,9,0,4,8,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step281246
  decide +kernel

theorem step121000 : Forces 13 101 11 [1,6,0,10,9,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step192903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192904⟩, True.intro⟩, True.intro⟩, step192905⟩, True.intro⟩, True.intro⟩, step192906⟩, step192907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192908 : Forces 13 101 12 [1,6,0,0,9,10,4,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step192909 : Forces 13 101 12 [1,6,11,0,9,10,4,8,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step364507 : Forces 13 101 14 [1,6,0,11,9,10,4,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step364508 : Forces 13 101 14 [1,6,13,11,9,10,4,8,0,0,2,3] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step435704 : Forces 13 101 16 [1,6,0,11,9,10,4,8,13,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435705 : Forces 13 101 16 [1,6,15,11,9,10,4,8,13,0,2,3] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step435706 : Forces 13 101 16 [1,6,0,11,9,10,4,8,13,15,2,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step411879 : Forces 13 101 15 [1,6,0,11,9,10,4,8,13,0,2,3] [] Required := by
  refine splitGap ?_ step435704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364509 : Forces 13 101 14 [1,6,0,11,9,10,4,8,13,0,2,3] [] Required := by
  refine advance 5 7 ?_ step411879
  decide +kernel

theorem step445704 : Forces 13 101 17 [1,6,0,11,9,10,4,8,0,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445705 : Forces 13 101 17 [1,6,16,11,9,10,4,8,0,13,2,3] [] Required := by
  refine collision 1 3 5 8 22 ?_
  decide +kernel

theorem step445706 : Forces 13 101 17 [1,6,0,11,9,10,4,8,16,13,2,3] [] Required := by
  refine collision 3 7 8 12 34 ?_
  decide +kernel

theorem step435707 : Forces 13 101 16 [1,6,0,11,9,10,4,8,0,13,2,3] [] Required := by
  refine splitGap ?_ step445704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411880 : Forces 13 101 15 [1,6,0,11,9,10,4,8,0,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435707
  decide +kernel

theorem step364510 : Forces 13 101 14 [1,6,0,11,9,10,4,8,0,13,2,3] [] Required := by
  refine advance 5 7 ?_ step411880
  decide +kernel

theorem step281247 : Forces 13 101 13 [1,6,0,11,9,10,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step364507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364509⟩, step364510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192910 : Forces 13 101 12 [1,6,0,11,9,10,4,8,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281247
  decide +kernel

theorem step192911 : Forces 13 101 12 [1,6,0,0,9,10,4,8,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step192912 : Forces 13 101 12 [1,6,0,0,9,10,4,8,0,11,2,3] [] Required := by
  refine priced 2 [(2,p 0x25291218c6)] ?_
  decide +kernel

theorem step121001 : Forces 13 101 11 [1,6,0,0,9,10,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step192908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192909⟩, step192910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192911⟩, step192912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192913 : Forces 13 101 12 [1,6,0,0,9,0,4,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step192914 : Forces 13 101 12 [1,6,11,0,9,0,4,8,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step364511 : Forces 13 101 14 [1,6,0,11,9,0,4,8,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step364512 : Forces 13 101 14 [1,6,13,11,9,0,4,8,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step364513 : Forces 13 101 14 [1,6,0,11,9,13,4,8,10,0,2,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step364514 : Forces 13 101 14 [1,6,0,11,9,0,4,8,10,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step281248 : Forces 13 101 13 [1,6,0,11,9,0,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step364511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364512⟩, True.intro⟩, True.intro⟩, step364513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192915 : Forces 13 101 12 [1,6,0,11,9,0,4,8,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281248
  decide +kernel

theorem step364515 : Forces 13 101 14 [1,6,0,0,9,11,4,8,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step364516 : Forces 13 101 14 [1,6,13,0,9,11,4,8,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step364517 : Forces 13 101 14 [1,6,0,13,9,11,4,8,10,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step364518 : Forces 13 101 14 [1,6,0,0,9,11,4,8,10,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step281249 : Forces 13 101 13 [1,6,0,0,9,11,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step364515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364516⟩, step364517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192916 : Forces 13 101 12 [1,6,0,0,9,11,4,8,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281249
  decide +kernel

theorem step192917 : Forces 13 101 12 [1,6,0,0,9,0,4,8,10,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step121002 : Forces 13 101 11 [1,6,0,0,9,0,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step192913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192914⟩, step192915⟩, True.intro⟩, step192916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121003 : Forces 13 101 11 [1,6,0,0,9,0,4,8,0,10,2,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step65883 : Forces 13 101 10 [1,6,0,0,9,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step120998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120999⟩, step121000⟩, True.intro⟩, step121001⟩, True.intro⟩, True.intro⟩, step121002⟩, step121003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121004 : Forces 13 101 11 [1,6,0,0,0,9,4,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step121005 : Forces 13 101 11 [1,6,10,0,0,9,4,8,0,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x172529162108),(1,p 0x2529162108)] ?_
  decide +kernel

theorem step192918 : Forces 13 101 12 [1,6,0,10,0,9,4,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step192919 : Forces 13 101 12 [1,6,11,10,0,9,4,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step192920 : Forces 13 101 12 [1,6,0,10,11,9,4,8,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step411881 : Forces 13 101 15 [1,6,0,10,0,9,4,8,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step411882 : Forces 13 101 15 [1,6,14,10,0,9,4,8,11,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step411883 : Forces 13 101 15 [1,6,0,10,14,9,4,8,11,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step411884 : Forces 13 101 15 [1,6,0,10,0,9,4,8,11,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step364519 : Forces 13 101 14 [1,6,0,10,0,9,4,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step411881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411882⟩, True.intro⟩, step411883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281250 : Forces 13 101 13 [1,6,0,10,0,9,4,8,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364519
  decide +kernel

theorem step192921 : Forces 13 101 12 [1,6,0,10,0,9,4,8,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281250
  decide +kernel

theorem step192922 : Forces 13 101 12 [1,6,0,10,0,9,4,8,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step121006 : Forces 13 101 11 [1,6,0,10,0,9,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step192918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192919⟩, True.intro⟩, step192920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192921⟩, step192922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192923 : Forces 13 101 12 [1,6,0,0,10,9,4,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step192924 : Forces 13 101 12 [1,6,11,0,10,9,4,8,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step192925 : Forces 13 101 12 [1,6,0,11,10,9,4,8,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step192926 : Forces 13 101 12 [1,6,0,0,10,9,4,8,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step192927 : Forces 13 101 12 [1,6,0,0,10,9,4,8,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step121007 : Forces 13 101 11 [1,6,0,0,10,9,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step192923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192924⟩, step192925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192926⟩, step192927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192928 : Forces 13 101 12 [1,6,0,0,0,9,4,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step192929 : Forces 13 101 12 [1,6,11,0,0,9,4,8,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step411885 : Forces 13 101 15 [1,6,0,11,0,9,4,8,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step411886 : Forces 13 101 15 [1,6,14,11,0,9,4,8,10,0,2,3] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step435708 : Forces 13 101 16 [1,6,0,11,14,9,4,8,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435709 : Forces 13 101 16 [1,6,15,11,14,9,4,8,10,0,2,3] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step435710 : Forces 13 101 16 [1,6,0,11,14,9,4,8,10,15,2,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step411887 : Forces 13 101 15 [1,6,0,11,14,9,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step435708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411888 : Forces 13 101 15 [1,6,0,11,0,9,4,8,10,14,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step364520 : Forces 13 101 14 [1,6,0,11,0,9,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step411885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411886⟩, True.intro⟩, step411887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281251 : Forces 13 101 13 [1,6,0,11,0,9,4,8,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364520
  decide +kernel

theorem step192930 : Forces 13 101 12 [1,6,0,11,0,9,4,8,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281251
  decide +kernel

theorem step411889 : Forces 13 101 15 [1,6,0,0,11,9,4,8,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step411890 : Forces 13 101 15 [1,6,14,0,11,9,4,8,10,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step435711 : Forces 13 101 16 [1,6,0,14,11,9,4,8,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435712 : Forces 13 101 16 [1,6,15,14,11,9,4,8,10,0,2,3] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step435713 : Forces 13 101 16 [1,6,0,14,11,9,4,8,10,15,2,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step411891 : Forces 13 101 15 [1,6,0,14,11,9,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step435711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411892 : Forces 13 101 15 [1,6,0,0,11,9,4,8,10,14,2,3] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step364521 : Forces 13 101 14 [1,6,0,0,11,9,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step411889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411890⟩, step411891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281252 : Forces 13 101 13 [1,6,0,0,11,9,4,8,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364521
  decide +kernel

theorem step192931 : Forces 13 101 12 [1,6,0,0,11,9,4,8,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281252
  decide +kernel

theorem step192932 : Forces 13 101 12 [1,6,0,0,0,9,4,8,10,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step121008 : Forces 13 101 11 [1,6,0,0,0,9,4,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step192928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192929⟩, step192930⟩, step192931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121009 : Forces 13 101 11 [1,6,0,0,0,9,4,8,0,10,2,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step65884 : Forces 13 101 10 [1,6,0,0,0,9,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step121004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121005⟩, step121006⟩, step121007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121008⟩, step121009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121010 : Forces 13 101 11 [1,6,0,0,0,0,4,8,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step121011 : Forces 13 101 11 [1,6,10,0,0,0,4,8,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step192933 : Forces 13 101 12 [1,6,0,10,0,0,4,8,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step192934 : Forces 13 101 12 [1,6,11,10,0,0,4,8,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step192935 : Forces 13 101 12 [1,6,0,10,11,0,4,8,9,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step364522 : Forces 13 101 14 [1,6,0,10,0,11,4,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364523 : Forces 13 101 14 [1,6,13,10,0,11,4,8,9,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step364524 : Forces 13 101 14 [1,6,0,10,13,11,4,8,9,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step364525 : Forces 13 101 14 [1,6,0,10,0,11,4,8,9,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step281253 : Forces 13 101 13 [1,6,0,10,0,11,4,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step364522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364523⟩, True.intro⟩, step364524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192936 : Forces 13 101 12 [1,6,0,10,0,11,4,8,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281253
  decide +kernel

theorem step192937 : Forces 13 101 12 [1,6,0,10,0,0,4,8,9,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step121012 : Forces 13 101 11 [1,6,0,10,0,0,4,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step192933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192934⟩, True.intro⟩, step192935⟩, step192936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192938 : Forces 13 101 12 [1,6,0,0,10,0,4,8,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step192939 : Forces 13 101 12 [1,6,11,0,10,0,4,8,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step192940 : Forces 13 101 12 [1,6,0,11,10,0,4,8,9,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step192941 : Forces 13 101 12 [1,6,0,0,10,11,4,8,9,0,2,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step192942 : Forces 13 101 12 [1,6,0,0,10,0,4,8,9,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step121013 : Forces 13 101 11 [1,6,0,0,10,0,4,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step192938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192939⟩, step192940⟩, True.intro⟩, step192941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192943 : Forces 13 101 12 [1,6,0,0,0,10,4,8,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step192944 : Forces 13 101 12 [1,6,11,0,0,10,4,8,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step364526 : Forces 13 101 14 [1,6,0,11,0,10,4,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364527 : Forces 13 101 14 [1,6,13,11,0,10,4,8,9,0,2,3] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step435714 : Forces 13 101 16 [1,6,0,11,13,10,4,8,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435715 : Forces 13 101 16 [1,6,15,11,13,10,4,8,9,0,2,3] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step435716 : Forces 13 101 16 [1,6,0,11,13,10,4,8,9,15,2,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step411893 : Forces 13 101 15 [1,6,0,11,13,10,4,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step435714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364528 : Forces 13 101 14 [1,6,0,11,13,10,4,8,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step411893
  decide +kernel

theorem step364529 : Forces 13 101 14 [1,6,0,11,0,10,4,8,9,13,2,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step281254 : Forces 13 101 13 [1,6,0,11,0,10,4,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step364526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364527⟩, True.intro⟩, step364528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192945 : Forces 13 101 12 [1,6,0,11,0,10,4,8,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281254
  decide +kernel

theorem step192946 : Forces 13 101 12 [1,6,0,0,11,10,4,8,9,0,2,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step192947 : Forces 13 101 12 [1,6,0,0,0,10,4,8,9,11,2,3] [] Required := by
  refine collision 5 8 8 11 22 ?_
  decide +kernel

theorem step121014 : Forces 13 101 11 [1,6,0,0,0,10,4,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step192943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192944⟩, step192945⟩, step192946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121015 : Forces 13 101 11 [1,6,0,0,0,0,4,8,9,10,2,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step65885 : Forces 13 101 10 [1,6,0,0,0,0,4,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step121010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121011⟩, step121012⟩, step121013⟩, step121014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65886 : Forces 13 101 10 [1,6,0,0,0,0,4,8,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x25291a59218c6)] ?_
  decide +kernel

theorem step31106 : Forces 13 101 9 [1,6,0,0,0,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step65880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65881⟩, step65882⟩, step65883⟩, step65884⟩, True.intro⟩, True.intro⟩, step65885⟩, step65886⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
