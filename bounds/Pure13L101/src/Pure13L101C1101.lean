import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step15714 : Forces 13 101 8 [1,5,7,3,0,0,0,0,4,0,0,2] [] Required := by
  refine priced 10000 [(238,p 0xcb2629255344f1ca40e51862883142),(476,p 0xcb2629255344d18a40a51852882942),(715,p 0x1964a5249a279a2948),(714,p 0x65529492679e294a),(714,p 0x19294a2679e294a)] ?_
  decide +kernel

theorem step15715 : Forces 13 101 8 [1,5,0,3,7,0,0,0,4,0,0,2] [] Required := by
  refine priced 10001 [(556,p 0xcb262926534c831439882c518828c2),(555,p 0xcb2629255344731439882c518828c2),(1111,p 0x64a52889e318c)] ?_
  decide +kernel

theorem step35164 : Forces 13 101 9 [1,5,0,3,0,7,0,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step35165 : Forces 13 101 9 [1,5,8,3,0,7,0,0,4,0,0,2] [] Required := by
  refine priced 10002 [(462,p 0x659314932a92730f1ca40c51862883142),(153,p 0x1964c524aa649cc3c62902946),(462,p 0xcb262924d320e61e3148),(154,p 0xcb262924d320e61a3148),(307,p 0xcaa52924d31ce6162948)] ?_
  decide +kernel

theorem step35166 : Forces 13 101 9 [1,5,0,3,8,7,0,0,4,0,0,2] [] Required := by
  refine priced 10001 [(526,p 0x659314932a92730939441c834618830c2),(527,p 0x65931492a990730739439c82c418820c2),(1052,p 0x325294)] ?_
  decide +kernel

theorem step35167 : Forces 13 101 9 [1,5,0,3,0,7,8,0,4,0,0,2] [] Required := by
  refine priced 10003 [(357,p 0x65931492a4a0e25061e394834518828c2),(1072,p 0x65931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step35168 : Forces 13 101 9 [1,5,0,3,0,7,0,8,4,0,0,2] [] Required := by
  refine priced 10001 [(769,p 0x659314918a41524e622394834518828c2),(193,p 0x659314914a41324e61a314824418820c2),(192,p 0x659294914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step35169 : Forces 13 101 9 [1,5,0,3,0,7,0,0,4,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a862d265524e61e394834518828c2),(1,p 0x64c5a862d255320e61e394824418820c2)] ?_
  decide +kernel

theorem step74960 : Forces 13 101 10 [1,5,0,3,0,7,0,0,4,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74961 : Forces 13 101 10 [1,5,9,3,0,7,0,0,4,0,8,2] [] Required := by
  refine priced 10003 [(571,p 0x1931492a992730f1ca40c51852882942),(858,p 0x64c524aa649cc3462902946)] ?_
  decide +kernel

theorem step211128 : Forces 13 101 12 [1,5,0,3,9,7,0,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step211129 : Forces 13 101 12 [1,5,11,3,9,7,0,0,4,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step211130 : Forces 13 101 12 [1,5,0,3,9,7,11,0,4,0,8,2] [] Required := by
  refine priced 10001 [(526,p 0xc98a4992907128309414420834618830c2),(527,p 0x32629254941c420c2c418820c2),(1052,p 0x5294)] ?_
  decide +kernel

theorem step211131 : Forces 13 101 12 [1,5,0,3,9,7,0,11,4,0,8,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520c96730939449c834618830c2),(1,p 0xc98a48c520992730839439c834518828c2),(2,p 0xc98a48c520992730739439c834518828c2),(1,p 0xc98a48c520992730739439c834418820c2)] ?_
  decide +kernel

theorem step211132 : Forces 13 101 12 [1,5,0,3,9,7,0,0,4,11,8,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step134794 : Forces 13 101 11 [1,5,0,3,9,7,0,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step211128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211130⟩, step211131⟩, True.intro⟩, step211132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74962 : Forces 13 101 10 [1,5,0,3,9,7,0,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134794
  decide +kernel

theorem step74963 : Forces 13 101 10 [1,5,0,3,0,7,9,0,4,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step211133 : Forces 13 101 12 [1,5,0,3,0,7,0,9,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211134 : Forces 13 101 12 [1,5,11,3,0,7,0,9,4,0,8,2] [] Required := by
  refine priced 25 [(2,p 0xc98a48c520992730f1ca40c51852882942),(1,p 0x32629229482649cc3462902946)] ?_
  decide +kernel

theorem step211135 : Forces 13 101 12 [1,5,0,3,11,7,0,9,4,0,8,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520c96730939449c834618830c2),(1,p 0xc98a48c520992730839439c834518828c2),(2,p 0xc98a48c520992730739439c834518828c2),(1,p 0xc98a48c520992730739439c834418820c2)] ?_
  decide +kernel

theorem step303696 : Forces 13 101 13 [1,5,0,3,0,7,11,9,4,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303697 : Forces 13 101 13 [1,5,12,3,0,7,11,9,4,0,8,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step303698 : Forces 13 101 13 [1,5,0,3,12,7,11,9,4,0,8,2] [] Required := by
  refine priced 10000 [(811,p 0xc98a48c520528e34518828c2),(270,p 0x3252922c418820c2)] ?_
  decide +kernel

theorem step303699 : Forces 13 101 13 [1,5,0,3,0,7,11,9,4,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step211136 : Forces 13 101 12 [1,5,0,3,0,7,11,9,4,0,8,2] [] Required := by
  refine splitGap ?_ step303696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303697⟩, True.intro⟩, step303698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211137 : Forces 13 101 12 [1,5,0,3,0,7,0,9,4,11,8,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step134795 : Forces 13 101 11 [1,5,0,3,0,7,0,9,4,0,8,2] [] Required := by
  refine splitGap ?_ step211133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211134⟩, True.intro⟩, step211135⟩, True.intro⟩, step211136⟩, True.intro⟩, True.intro⟩, step211137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74964 : Forces 13 101 10 [1,5,0,3,0,7,0,9,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134795
  decide +kernel

theorem step74965 : Forces 13 101 10 [1,5,0,3,0,7,0,0,4,9,8,2] [] Required := by
  refine priced 7 [(1,p 0x5d320e61e39482c418820c2)] ?_
  decide +kernel

theorem step35170 : Forces 13 101 9 [1,5,0,3,0,7,0,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step74960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74961⟩, True.intro⟩, step74962⟩, True.intro⟩, step74963⟩, step74964⟩, True.intro⟩, step74965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15716 : Forces 13 101 8 [1,5,0,3,0,7,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step35164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35165⟩, True.intro⟩, step35166⟩, True.intro⟩, step35167⟩, step35168⟩, True.intro⟩, step35169⟩, step35170⟩, True.intro⟩
  decide +kernel

theorem step35171 : Forces 13 101 9 [1,5,0,3,0,0,7,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step35172 : Forces 13 101 9 [1,5,8,3,0,0,7,0,4,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step35173 : Forces 13 101 9 [1,5,0,3,8,0,7,0,4,0,0,2] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step35174 : Forces 13 101 9 [1,5,0,3,0,8,7,0,4,0,0,2] [] Required := by
  refine priced 10003 [(357,p 0x65931492a4a0e25061e394834518828c2),(1072,p 0x65931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step35175 : Forces 13 101 9 [1,5,0,3,0,0,7,8,4,0,0,2] [] Required := by
  refine priced 10003 [(201,p 0x659314918a40c51caa649483c618830c2),(482,p 0x659314918a40a51c9a239482c518828c2),(160,p 0x659314914a40a51c99e39482c418820c2),(322,p 0x1964a524896294824418820c2)] ?_
  decide +kernel

theorem step35176 : Forces 13 101 9 [1,5,0,3,0,0,7,0,4,8,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step74966 : Forces 13 101 10 [1,5,0,3,0,0,7,0,4,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step74967 : Forces 13 101 10 [1,5,9,3,0,0,7,0,4,0,8,2] [] Required := by
  refine priced 10001 [(345,p 0x1931492a4a0e4cf1ca40c51852882942),(172,p 0x1931492a4a0e44f18a40a51852882942),(690,p 0x3262924c941c89e3148),(172,p 0x3262924c941c79a2948),(604,p 0x2a52924c941c7962948)] ?_
  decide +kernel

theorem step74968 : Forces 13 101 10 [1,5,0,3,9,0,7,0,4,0,8,2] [] Required := by
  refine priced 10002 [(130,p 0x19314932620e54931449883c618830c2),(519,p 0x1931492e520e4c731439882c518828c2),(520,p 0x1931492a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step74969 : Forces 13 101 10 [1,5,0,3,0,9,7,0,4,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step211138 : Forces 13 101 12 [1,5,0,3,0,0,7,9,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211139 : Forces 13 101 12 [1,5,11,3,0,0,7,9,4,0,8,2] [] Required := by
  refine collision 0 4 6 9 20 ?_
  decide +kernel

theorem step211140 : Forces 13 101 12 [1,5,0,3,11,0,7,9,4,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831441882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step303700 : Forces 13 101 13 [1,5,0,3,0,11,7,9,4,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303701 : Forces 13 101 13 [1,5,12,3,0,11,7,9,4,0,8,2] [] Required := by
  refine collision 1 4 6 9 20 ?_
  decide +kernel

theorem step303702 : Forces 13 101 13 [1,5,0,3,12,11,7,9,4,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e34518828c2),(454,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step303703 : Forces 13 101 13 [1,5,0,3,0,11,7,9,4,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step211141 : Forces 13 101 12 [1,5,0,3,0,11,7,9,4,0,8,2] [] Required := by
  refine splitGap ?_ step303700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303701⟩, True.intro⟩, step303702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211142 : Forces 13 101 12 [1,5,0,3,0,0,7,9,4,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step134796 : Forces 13 101 11 [1,5,0,3,0,0,7,9,4,0,8,2] [] Required := by
  refine splitGap ?_ step211138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211139⟩, True.intro⟩, step211140⟩, step211141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74970 : Forces 13 101 10 [1,5,0,3,0,0,7,9,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134796
  decide +kernel

theorem step74971 : Forces 13 101 10 [1,5,0,3,0,0,7,0,4,9,8,2] [] Required := by
  refine priced 10002 [(714,p 0x5ca41c99e39482c518820c2),(715,p 0x54941c79e394824418820c2)] ?_
  decide +kernel

theorem step35177 : Forces 13 101 9 [1,5,0,3,0,0,7,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step74966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74967⟩, True.intro⟩, step74968⟩, step74969⟩, True.intro⟩, step74970⟩, True.intro⟩, step74971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15717 : Forces 13 101 8 [1,5,0,3,0,0,7,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step35171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35172⟩, True.intro⟩, step35173⟩, step35174⟩, True.intro⟩, step35175⟩, True.intro⟩, step35176⟩, step35177⟩, True.intro⟩
  decide +kernel

theorem step15718 : Forces 13 101 8 [1,5,0,3,0,0,0,7,4,0,0,2] [] Required := by
  refine priced 10001 [(741,p 0xcb2629231482a9a2394834518828c2),(370,p 0xcb2629229482699a31482c418820c2),(370,p 0x316b1e318c)] ?_
  decide +kernel

theorem step15719 : Forces 13 101 8 [1,5,0,3,0,0,0,0,4,7,0,2] [] Required := by
  refine priced 10000 [(95,p 0xc98b50c5a4caa9a239482c518828c2),(381,p 0xc98b50c5a4caa99e39482c418820c2),(95,p 0xc98b50c5a4ca699e39482c418820c2),(699,p 0xc98b50c5a4aa679e39482c418820c2),(127,p 0xc98b50c5a4aa679a314824418820c2),(79,p 0x19316a18b4933cf34629020c6)] ?_
  decide +kernel

end Pure13L101
