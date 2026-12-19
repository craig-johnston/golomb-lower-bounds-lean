import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20459 : Forces 13 101 8 [3,1,0,6,0,0,0,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a239482c518828c2),(1,p 0x1964c5249a689e314824418820c2),(1,p 0x64c5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step20460 : Forces 13 101 8 [3,1,7,6,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb262926534d11ca40a51852882942),(1,p 0x1964c5249a689e3148),(1,p 0x64c5289a279a2948)] ?_
  decide +kernel

theorem step20461 : Forces 13 101 8 [3,1,0,6,7,0,0,0,5,0,0,2] [] Required := by
  refine priced 9997 [(357,p 0xcb262926554c8314398834618828c2),(357,p 0xcb262926554c831439882c518828c2),(357,p 0xcb2629255344731439882c518820c2),(358,p 0x19294a1e318c)] ?_
  decide +kernel

theorem step46869 : Forces 13 101 9 [3,1,0,6,0,7,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step46870 : Forces 13 101 9 [3,1,8,6,0,7,0,0,5,0,0,2] [] Required := by
  refine priced 10001 [(423,p 0x65931492aa92730f1ca40c51862882942),(140,p 0xcb2629255320e61e3148),(423,p 0xcb252925511ce61a2948),(141,p 0xcb252924d11ce61a2948),(774,p 0x3262944d11ce61a2948),(71,p 0xc94a513447398294a),(563,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step46871 : Forces 13 101 9 [3,1,0,6,8,7,0,0,5,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314932a92730839439c834618828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step46872 : Forces 13 101 9 [3,1,0,6,0,7,8,0,5,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step46873 : Forces 13 101 9 [3,1,0,6,0,7,0,8,5,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314918a41524e622394834618828c2),(1,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step46874 : Forces 13 101 9 [3,1,0,6,0,7,0,0,5,8,0,2] [] Required := by
  refine priced 10003 [(112,p 0x64c5a862d265528e622394834618830c2),(113,p 0x64c5a862d265524e622394834618828c2),(224,p 0x64c5a862d255320e61e394824418820c2),(1012,p 0x64c5a862d255320e61e314824418820c2),(786,p 0xb5ac294a)] ?_
  decide +kernel

theorem step96198 : Forces 13 101 10 [3,1,0,6,0,7,0,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96199 : Forces 13 101 10 [3,1,9,6,0,7,0,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step245818 : Forces 13 101 12 [3,1,0,6,9,7,0,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step245819 : Forces 13 101 12 [3,1,11,6,9,7,0,0,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step341850 : Forces 13 101 13 [3,1,0,6,9,7,11,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341851 : Forces 13 101 13 [3,1,12,6,9,7,11,0,5,0,8,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step341852 : Forces 13 101 13 [3,1,0,6,9,7,11,12,5,0,8,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e34618828c2),(527,p 0x64c52462902c518820c2)] ?_
  decide +kernel

theorem step341853 : Forces 13 101 13 [3,1,0,6,9,7,11,0,5,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step245820 : Forces 13 101 12 [3,1,0,6,9,7,11,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step341850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341852⟩, True.intro⟩, step341853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245821 : Forces 13 101 12 [3,1,0,6,9,7,0,11,5,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step245822 : Forces 13 101 12 [3,1,0,6,9,7,0,0,5,11,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step161023 : Forces 13 101 11 [3,1,0,6,9,7,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step245818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245820⟩, step245821⟩, True.intro⟩, step245822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96200 : Forces 13 101 10 [3,1,0,6,9,7,0,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161023
  decide +kernel

theorem step245823 : Forces 13 101 12 [3,1,0,6,0,7,9,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step245824 : Forces 13 101 12 [3,1,11,6,0,7,9,0,5,0,8,2] [] Required := by
  refine priced 10002 [(147,p 0xc98a493250712830f1ca40a51852882942),(1324,p 0x193149264a0e21061e3148),(147,p 0x192d49264a0e21061e3148),(441,p 0x14a51325071a2948)] ?_
  decide +kernel

theorem step341854 : Forces 13 101 13 [3,1,0,6,11,7,9,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341855 : Forces 13 101 13 [3,1,12,6,11,7,9,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step341856 : Forces 13 101 13 [3,1,0,6,11,7,9,12,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step341857 : Forces 13 101 13 [3,1,0,6,11,7,9,0,5,12,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step245825 : Forces 13 101 12 [3,1,0,6,11,7,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step341854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341856⟩, True.intro⟩, step341857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245826 : Forces 13 101 12 [3,1,0,6,0,7,9,11,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step245827 : Forces 13 101 12 [3,1,0,6,0,7,9,0,5,11,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step161024 : Forces 13 101 11 [3,1,0,6,0,7,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step245823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245824⟩, True.intro⟩, step245825⟩, True.intro⟩, True.intro⟩, step245826⟩, True.intro⟩, step245827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96201 : Forces 13 101 10 [3,1,0,6,0,7,9,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161024
  decide +kernel

theorem step245828 : Forces 13 101 12 [3,1,0,6,0,7,0,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245829 : Forces 13 101 12 [3,1,11,6,0,7,0,9,5,0,8,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step245830 : Forces 13 101 12 [3,1,0,6,11,7,0,9,5,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step341858 : Forces 13 101 13 [3,1,0,6,0,7,11,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341859 : Forces 13 101 13 [3,1,12,6,0,7,11,9,5,0,8,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step341860 : Forces 13 101 13 [3,1,0,6,12,7,11,9,5,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step341861 : Forces 13 101 13 [3,1,0,6,0,7,11,9,5,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step245831 : Forces 13 101 12 [3,1,0,6,0,7,11,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step341858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341859⟩, True.intro⟩, step341860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245832 : Forces 13 101 12 [3,1,0,6,0,7,0,9,5,11,8,2] [] Required := by
  refine priced 17 [(1,p 0x1524e62239482c518828c2),(1,p 0x1324e61e31482c518820c2)] ?_
  decide +kernel

theorem step161025 : Forces 13 101 11 [3,1,0,6,0,7,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step245828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245829⟩, True.intro⟩, step245830⟩, True.intro⟩, step245831⟩, True.intro⟩, True.intro⟩, step245832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96202 : Forces 13 101 10 [3,1,0,6,0,7,0,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161025
  decide +kernel

theorem step96203 : Forces 13 101 10 [3,1,0,6,0,7,0,0,5,9,8,2] [] Required := by
  refine priced 9999 [(385,p 0x65524e61e39482c518820c2),(384,p 0x55320e61e394824418820c2),(769,p 0x5531ce61e314824418820c2),(770,p 0x294a)] ?_
  decide +kernel

theorem step46875 : Forces 13 101 9 [3,1,0,6,0,7,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96199⟩, True.intro⟩, step96200⟩, True.intro⟩, step96201⟩, step96202⟩, True.intro⟩, step96203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20462 : Forces 13 101 8 [3,1,0,6,0,7,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step46869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46870⟩, True.intro⟩, step46871⟩, True.intro⟩, step46872⟩, step46873⟩, True.intro⟩, step46874⟩, step46875⟩, True.intro⟩
  decide +kernel

theorem step46876 : Forces 13 101 9 [3,1,0,6,0,0,7,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step46877 : Forces 13 101 9 [3,1,8,6,0,0,7,0,5,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step46878 : Forces 13 101 9 [3,1,0,6,8,0,7,0,5,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step46879 : Forces 13 101 9 [3,1,0,6,0,8,7,0,5,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step46880 : Forces 13 101 9 [3,1,0,6,0,0,7,8,5,0,0,2] [] Required := by
  refine priced 10000 [(758,p 0x659314918a40a51c9a239482c518828c2),(151,p 0x659314914a40a51c9a239482c518828c2),(303,p 0x1964a52489a294824418820c2),(606,p 0xb5ac318c)] ?_
  decide +kernel

theorem step46881 : Forces 13 101 9 [3,1,0,6,0,0,7,0,5,8,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step96204 : Forces 13 101 10 [3,1,0,6,0,0,7,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step96205 : Forces 13 101 10 [3,1,9,6,0,0,7,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step245833 : Forces 13 101 12 [3,1,0,6,9,0,7,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step245834 : Forces 13 101 12 [3,1,11,6,9,0,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step341862 : Forces 13 101 13 [3,1,0,6,9,11,7,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341863 : Forces 13 101 13 [3,1,12,6,9,11,7,0,5,0,8,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step341864 : Forces 13 101 13 [3,1,0,6,9,11,7,12,5,0,8,2] [] Required := by
  refine priced 28 [(2,p 0xc98a48c520528e2c518828c2),(1,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step341865 : Forces 13 101 13 [3,1,0,6,9,11,7,0,5,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step245835 : Forces 13 101 12 [3,1,0,6,9,11,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step341862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341864⟩, True.intro⟩, step341865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245836 : Forces 13 101 12 [3,1,0,6,9,0,7,11,5,0,8,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e4c9314418834618828c2),(4,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x318c1c318818c2)] ?_
  decide +kernel

theorem step245837 : Forces 13 101 12 [3,1,0,6,9,0,7,0,5,11,8,2] [] Required := by
  refine priced 10000 [(741,p 0x32520e4c731439882c518828c2),(370,p 0x2e4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step161026 : Forces 13 101 11 [3,1,0,6,9,0,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step245833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245834⟩, True.intro⟩, True.intro⟩, step245835⟩, True.intro⟩, step245836⟩, True.intro⟩, step245837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96206 : Forces 13 101 10 [3,1,0,6,9,0,7,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161026
  decide +kernel

theorem step245838 : Forces 13 101 12 [3,1,0,6,0,9,7,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step245839 : Forces 13 101 12 [3,1,11,6,0,9,7,0,5,0,8,2] [] Required := by
  refine priced 10002 [(147,p 0xc98a493250712830f1ca40a51852882942),(1324,p 0x193149264a0e21061e3148),(147,p 0x192d49264a0e21061e3148),(441,p 0x14a51325071a2948)] ?_
  decide +kernel

theorem step341866 : Forces 13 101 13 [3,1,0,6,11,9,7,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341867 : Forces 13 101 13 [3,1,12,6,11,9,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step341868 : Forces 13 101 13 [3,1,0,6,11,9,7,12,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step341869 : Forces 13 101 13 [3,1,0,6,11,9,7,0,5,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step245840 : Forces 13 101 12 [3,1,0,6,11,9,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step341866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341868⟩, True.intro⟩, step341869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245841 : Forces 13 101 12 [3,1,0,6,0,9,7,11,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step245842 : Forces 13 101 12 [3,1,0,6,0,9,7,0,5,11,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step161027 : Forces 13 101 11 [3,1,0,6,0,9,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step245838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245839⟩, True.intro⟩, step245840⟩, True.intro⟩, True.intro⟩, step245841⟩, True.intro⟩, step245842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96207 : Forces 13 101 10 [3,1,0,6,0,9,7,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161027
  decide +kernel

theorem step96208 : Forces 13 101 10 [3,1,0,6,0,0,7,9,5,0,8,2] [] Required := by
  refine priced 9997 [(588,p 0x19314918a40a51c9a239482c518828c2),(588,p 0xc98a48a52099e31482c518820c2),(589,p 0x318c)] ?_
  decide +kernel

theorem step96209 : Forces 13 101 10 [3,1,0,6,0,0,7,0,5,9,8,2] [] Required := by
  refine priced 9999 [(345,p 0x64a41c99e39482c518828c2),(345,p 0x54a41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step46882 : Forces 13 101 9 [3,1,0,6,0,0,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96205⟩, True.intro⟩, step96206⟩, step96207⟩, True.intro⟩, step96208⟩, True.intro⟩, step96209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20463 : Forces 13 101 8 [3,1,0,6,0,0,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step46876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46877⟩, True.intro⟩, step46878⟩, step46879⟩, True.intro⟩, step46880⟩, True.intro⟩, step46881⟩, step46882⟩, True.intro⟩
  decide +kernel

theorem step20464 : Forces 13 101 8 [3,1,0,6,0,0,0,7,5,0,0,2] [] Required := by
  refine priced 9997 [(588,p 0xcb2629231482a9a239482c518828c2),(588,p 0xcb2629229482699e31482c518820c2),(589,p 0xb5ac318c)] ?_
  decide +kernel

theorem step20465 : Forces 13 101 8 [3,1,0,6,0,0,0,0,5,7,0,2] [] Required := by
  refine priced 10002 [(476,p 0xc98b50c5a4caa89e39482c518828c2),(238,p 0xc98b50c5a4caa89e394824418820c2),(715,p 0xc98b50c5a4aa679e394824418820c2)] ?_
  decide +kernel

theorem step46883 : Forces 13 101 9 [3,1,0,6,0,0,0,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step46884 : Forces 13 101 9 [3,1,8,6,0,0,0,0,5,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step161028 : Forces 13 101 11 [3,1,0,6,8,0,0,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step161029 : Forces 13 101 11 [3,1,10,6,8,0,0,0,5,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step245843 : Forces 13 101 12 [3,1,0,6,8,10,0,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step245844 : Forces 13 101 12 [3,1,11,6,8,10,0,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step341870 : Forces 13 101 13 [3,1,0,6,8,10,11,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341871 : Forces 13 101 13 [3,1,12,6,8,10,11,0,5,0,7,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step400313 : Forces 13 101 14 [3,1,0,6,8,10,11,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400314 : Forces 13 101 14 [3,1,13,6,8,10,11,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step400315 : Forces 13 101 14 [3,1,0,6,8,10,11,12,5,13,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step341872 : Forces 13 101 13 [3,1,0,6,8,10,11,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step400313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341873 : Forces 13 101 13 [3,1,0,6,8,10,11,0,5,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step245845 : Forces 13 101 12 [3,1,0,6,8,10,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step341870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341872⟩, True.intro⟩, step341873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245846 : Forces 13 101 12 [3,1,0,6,8,10,0,11,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step245847 : Forces 13 101 12 [3,1,0,6,8,10,0,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step161030 : Forces 13 101 11 [3,1,0,6,8,10,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step245843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245845⟩, step245846⟩, True.intro⟩, step245847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245848 : Forces 13 101 12 [3,1,0,6,8,0,10,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step245849 : Forces 13 101 12 [3,1,11,6,8,0,10,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step341874 : Forces 13 101 13 [3,1,0,6,8,11,10,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341875 : Forces 13 101 13 [3,1,12,6,8,11,10,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step400316 : Forces 13 101 14 [3,1,0,6,8,11,10,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400317 : Forces 13 101 14 [3,1,13,6,8,11,10,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step400318 : Forces 13 101 14 [3,1,0,6,8,11,10,12,5,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step341876 : Forces 13 101 13 [3,1,0,6,8,11,10,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step400316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341877 : Forces 13 101 13 [3,1,0,6,8,11,10,0,5,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step245850 : Forces 13 101 12 [3,1,0,6,8,11,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step341874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341876⟩, True.intro⟩, step341877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245851 : Forces 13 101 12 [3,1,0,6,8,0,10,11,5,0,7,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step245852 : Forces 13 101 12 [3,1,0,6,8,0,10,0,5,11,7,2] [] Required := by
  refine priced 10000 [(741,p 0x32520e4c731439882c518828c2),(370,p 0x2e4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step161031 : Forces 13 101 11 [3,1,0,6,8,0,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step245848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245849⟩, True.intro⟩, True.intro⟩, step245850⟩, True.intro⟩, step245851⟩, True.intro⟩, step245852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161032 : Forces 13 101 11 [3,1,0,6,8,0,0,10,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step161033 : Forces 13 101 11 [3,1,0,6,8,0,0,0,5,10,7,2] [] Required := by
  refine priced 10000 [(667,p 0x6554c731439882c518828c2),(666,p 0x5533c7314318824418820c2),(667,p 0x1e318c)] ?_
  decide +kernel

theorem step96210 : Forces 13 101 10 [3,1,0,6,8,0,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step161028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161029⟩, True.intro⟩, True.intro⟩, step161030⟩, step161031⟩, step161032⟩, True.intro⟩, step161033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46885 : Forces 13 101 9 [3,1,0,6,8,0,0,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96210
  decide +kernel

theorem step161034 : Forces 13 101 11 [3,1,0,6,0,8,0,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161035 : Forces 13 101 11 [3,1,10,6,0,8,0,0,5,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step245853 : Forces 13 101 12 [3,1,0,6,10,8,0,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step245854 : Forces 13 101 12 [3,1,11,6,10,8,0,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step341878 : Forces 13 101 13 [3,1,0,6,10,8,11,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341879 : Forces 13 101 13 [3,1,12,6,10,8,11,0,5,0,7,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step400319 : Forces 13 101 14 [3,1,0,6,10,8,11,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400320 : Forces 13 101 14 [3,1,13,6,10,8,11,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step400321 : Forces 13 101 14 [3,1,0,6,10,8,11,12,5,13,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step341880 : Forces 13 101 13 [3,1,0,6,10,8,11,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step400319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341881 : Forces 13 101 13 [3,1,0,6,10,8,11,0,5,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step245855 : Forces 13 101 12 [3,1,0,6,10,8,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step341878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341880⟩, True.intro⟩, step341881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245856 : Forces 13 101 12 [3,1,0,6,10,8,0,11,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step245857 : Forces 13 101 12 [3,1,0,6,10,8,0,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step161036 : Forces 13 101 11 [3,1,0,6,10,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step245853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245855⟩, step245856⟩, True.intro⟩, step245857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245858 : Forces 13 101 12 [3,1,0,6,0,8,10,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step245859 : Forces 13 101 12 [3,1,11,6,0,8,10,0,5,0,7,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step341882 : Forces 13 101 13 [3,1,0,6,11,8,10,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341883 : Forces 13 101 13 [3,1,12,6,11,8,10,0,5,0,7,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step341884 : Forces 13 101 13 [3,1,0,6,11,8,10,12,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step341885 : Forces 13 101 13 [3,1,0,6,11,8,10,0,5,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step245860 : Forces 13 101 12 [3,1,0,6,11,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step341882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341884⟩, True.intro⟩, step341885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341886 : Forces 13 101 13 [3,1,0,6,0,8,10,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341887 : Forces 13 101 13 [3,1,12,6,0,8,10,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341888 : Forces 13 101 13 [3,1,0,6,12,8,10,11,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step341889 : Forces 13 101 13 [3,1,0,6,0,8,10,11,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step245861 : Forces 13 101 12 [3,1,0,6,0,8,10,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step341886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341887⟩, True.intro⟩, step341888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245862 : Forces 13 101 12 [3,1,0,6,0,8,10,0,5,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step161037 : Forces 13 101 11 [3,1,0,6,0,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step245858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245859⟩, True.intro⟩, step245860⟩, True.intro⟩, True.intro⟩, step245861⟩, True.intro⟩, step245862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245863 : Forces 13 101 12 [3,1,0,6,0,8,0,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245864 : Forces 13 101 12 [3,1,11,6,0,8,0,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341890 : Forces 13 101 13 [3,1,0,6,11,8,0,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341891 : Forces 13 101 13 [3,1,12,6,11,8,0,10,5,0,7,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step400322 : Forces 13 101 14 [3,1,0,6,11,8,12,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400323 : Forces 13 101 14 [3,1,13,6,11,8,12,10,5,0,7,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step400324 : Forces 13 101 14 [3,1,0,6,11,8,12,10,5,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step341892 : Forces 13 101 13 [3,1,0,6,11,8,12,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step400322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341893 : Forces 13 101 13 [3,1,0,6,11,8,0,10,5,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step245865 : Forces 13 101 12 [3,1,0,6,11,8,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step341890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341892⟩, True.intro⟩, True.intro⟩, step341893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341894 : Forces 13 101 13 [3,1,0,6,0,8,11,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341895 : Forces 13 101 13 [3,1,12,6,0,8,11,10,5,0,7,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step341896 : Forces 13 101 13 [3,1,0,6,12,8,11,10,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step341897 : Forces 13 101 13 [3,1,0,6,0,8,11,10,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step245866 : Forces 13 101 12 [3,1,0,6,0,8,11,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step341894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341895⟩, True.intro⟩, step341896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245867 : Forces 13 101 12 [3,1,0,6,0,8,0,10,5,11,7,2] [] Required := by
  refine priced 17 [(1,p 0x1524e62239482c518828c2),(1,p 0x1324e61e31482c518820c2)] ?_
  decide +kernel

theorem step161038 : Forces 13 101 11 [3,1,0,6,0,8,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step245863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245864⟩, True.intro⟩, step245865⟩, True.intro⟩, step245866⟩, True.intro⟩, True.intro⟩, step245867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161039 : Forces 13 101 11 [3,1,0,6,0,8,0,0,5,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step96211 : Forces 13 101 10 [3,1,0,6,0,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step161034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161035⟩, True.intro⟩, step161036⟩, True.intro⟩, step161037⟩, step161038⟩, True.intro⟩, step161039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46886 : Forces 13 101 9 [3,1,0,6,0,8,0,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96211
  decide +kernel

theorem step161040 : Forces 13 101 11 [3,1,0,6,0,0,8,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step161041 : Forces 13 101 11 [3,1,10,6,0,0,8,0,5,0,7,2] [] Required := by
  refine priced 5001 [(278,p 0x193149264a0e4cf1ca40a51852882942),(833,p 0x3252924c941c79a2948)] ?_
  decide +kernel

theorem step245868 : Forces 13 101 12 [3,1,0,6,10,0,8,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step245869 : Forces 13 101 12 [3,1,11,6,10,0,8,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step341898 : Forces 13 101 13 [3,1,0,6,10,11,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341899 : Forces 13 101 13 [3,1,12,6,10,11,8,0,5,0,7,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step400325 : Forces 13 101 14 [3,1,0,6,10,11,8,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400326 : Forces 13 101 14 [3,1,13,6,10,11,8,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step400327 : Forces 13 101 14 [3,1,0,6,10,11,8,12,5,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step341900 : Forces 13 101 13 [3,1,0,6,10,11,8,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step400325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341901 : Forces 13 101 13 [3,1,0,6,10,11,8,0,5,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step245870 : Forces 13 101 12 [3,1,0,6,10,11,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step341898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341900⟩, True.intro⟩, step341901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245871 : Forces 13 101 12 [3,1,0,6,10,0,8,11,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step245872 : Forces 13 101 12 [3,1,0,6,10,0,8,0,5,11,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161042 : Forces 13 101 11 [3,1,0,6,10,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step245868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245869⟩, True.intro⟩, True.intro⟩, step245870⟩, True.intro⟩, step245871⟩, True.intro⟩, step245872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245873 : Forces 13 101 12 [3,1,0,6,0,10,8,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step245874 : Forces 13 101 12 [3,1,11,6,0,10,8,0,5,0,7,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step341902 : Forces 13 101 13 [3,1,0,6,11,10,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341903 : Forces 13 101 13 [3,1,12,6,11,10,8,0,5,0,7,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step341904 : Forces 13 101 13 [3,1,0,6,11,10,8,12,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step341905 : Forces 13 101 13 [3,1,0,6,11,10,8,0,5,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step245875 : Forces 13 101 12 [3,1,0,6,11,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step341902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341904⟩, True.intro⟩, step341905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341906 : Forces 13 101 13 [3,1,0,6,0,10,8,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341907 : Forces 13 101 13 [3,1,12,6,0,10,8,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341908 : Forces 13 101 13 [3,1,0,6,12,10,8,11,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step341909 : Forces 13 101 13 [3,1,0,6,0,10,8,11,5,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step245876 : Forces 13 101 12 [3,1,0,6,0,10,8,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step341906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341907⟩, True.intro⟩, step341908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245877 : Forces 13 101 12 [3,1,0,6,0,10,8,0,5,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step161043 : Forces 13 101 11 [3,1,0,6,0,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step245873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245874⟩, True.intro⟩, step245875⟩, True.intro⟩, True.intro⟩, step245876⟩, True.intro⟩, step245877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245878 : Forces 13 101 12 [3,1,0,6,0,0,8,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step245879 : Forces 13 101 12 [3,1,11,6,0,0,8,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step245880 : Forces 13 101 12 [3,1,0,6,11,0,8,10,5,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e4c831439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step341910 : Forces 13 101 13 [3,1,0,6,0,11,8,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341911 : Forces 13 101 13 [3,1,12,6,0,11,8,10,5,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step341912 : Forces 13 101 13 [3,1,0,6,12,11,8,10,5,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step341913 : Forces 13 101 13 [3,1,0,6,0,11,8,10,5,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step245881 : Forces 13 101 12 [3,1,0,6,0,11,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step341910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341911⟩, True.intro⟩, step341912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245882 : Forces 13 101 12 [3,1,0,6,0,0,8,10,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step161044 : Forces 13 101 11 [3,1,0,6,0,0,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step245878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245879⟩, True.intro⟩, step245880⟩, step245881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161045 : Forces 13 101 11 [3,1,0,6,0,0,8,0,5,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step96212 : Forces 13 101 10 [3,1,0,6,0,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step161040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161041⟩, True.intro⟩, step161042⟩, step161043⟩, True.intro⟩, step161044⟩, True.intro⟩, step161045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46887 : Forces 13 101 9 [3,1,0,6,0,0,8,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96212
  decide +kernel

theorem step161046 : Forces 13 101 11 [3,1,0,6,0,0,0,8,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step161047 : Forces 13 101 11 [3,1,10,6,0,0,0,8,5,0,7,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a41344d18a40a51852882942),(1818,p 0xa52889a294a),(1818,p 0x79a294a),(1819,p 0x318c)] ?_
  decide +kernel

theorem step161048 : Forces 13 101 11 [3,1,0,6,10,0,0,8,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step245883 : Forces 13 101 12 [3,1,0,6,0,10,0,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245884 : Forces 13 101 12 [3,1,11,6,0,10,0,8,5,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step245885 : Forces 13 101 12 [3,1,0,6,11,10,0,8,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step341914 : Forces 13 101 13 [3,1,0,6,0,10,11,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341915 : Forces 13 101 13 [3,1,12,6,0,10,11,8,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step430726 : Forces 13 101 15 [3,1,0,6,12,10,11,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430727 : Forces 13 101 15 [3,1,14,6,12,10,11,8,5,0,7,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step430728 : Forces 13 101 15 [3,1,0,6,12,10,11,8,5,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step400328 : Forces 13 101 14 [3,1,0,6,12,10,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step430726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341916 : Forces 13 101 13 [3,1,0,6,12,10,11,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step400328
  decide +kernel

theorem step341917 : Forces 13 101 13 [3,1,0,6,0,10,11,8,5,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step245886 : Forces 13 101 12 [3,1,0,6,0,10,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step341914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341915⟩, True.intro⟩, step341916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245887 : Forces 13 101 12 [3,1,0,6,0,10,0,8,5,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161049 : Forces 13 101 11 [3,1,0,6,0,10,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step245883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245884⟩, True.intro⟩, step245885⟩, True.intro⟩, step245886⟩, True.intro⟩, True.intro⟩, step245887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245888 : Forces 13 101 12 [3,1,0,6,0,0,10,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step245889 : Forces 13 101 12 [3,1,11,6,0,0,10,8,5,0,7,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step245890 : Forces 13 101 12 [3,1,0,6,11,0,10,8,5,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e4c831439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step341918 : Forces 13 101 13 [3,1,0,6,0,11,10,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341919 : Forces 13 101 13 [3,1,12,6,0,11,10,8,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step341920 : Forces 13 101 13 [3,1,0,6,12,11,10,8,5,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step341921 : Forces 13 101 13 [3,1,0,6,0,11,10,8,5,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step245891 : Forces 13 101 12 [3,1,0,6,0,11,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step341918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341919⟩, True.intro⟩, step341920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245892 : Forces 13 101 12 [3,1,0,6,0,0,10,8,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step161050 : Forces 13 101 11 [3,1,0,6,0,0,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step245888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245889⟩, True.intro⟩, step245890⟩, step245891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161051 : Forces 13 101 11 [3,1,0,6,0,0,0,8,5,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step96213 : Forces 13 101 10 [3,1,0,6,0,0,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step161046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161047⟩, True.intro⟩, step161048⟩, step161049⟩, step161050⟩, True.intro⟩, True.intro⟩, step161051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46888 : Forces 13 101 9 [3,1,0,6,0,0,0,8,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96213
  decide +kernel

theorem step46889 : Forces 13 101 9 [3,1,0,6,0,0,0,0,5,8,7,2] [] Required := by
  refine priced 9998 [(370,p 0xcaa89e39482c518828c2),(741,p 0xba689e394824418820c2),(370,p 0xaa279a314824418820c2),(741,p 0x79a294a)] ?_
  decide +kernel

theorem step20466 : Forces 13 101 8 [3,1,0,6,0,0,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step46883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46884⟩, True.intro⟩, step46885⟩, step46886⟩, step46887⟩, step46888⟩, True.intro⟩, step46889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9195 : Forces 13 101 7 [3,1,0,6,0,0,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step20459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20460⟩, True.intro⟩, step20461⟩, step20462⟩, step20463⟩, step20464⟩, True.intro⟩, step20465⟩, step20466⟩, True.intro⟩
  decide +kernel

end Pure13L101
