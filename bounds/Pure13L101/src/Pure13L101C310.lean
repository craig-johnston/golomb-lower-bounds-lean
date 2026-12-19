import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1924 : Forces 13 101 6 [1,0,0,4,0,2,0,0,0,0,3,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca649cc4472905962882),(1,p 0x64c62ccb29a641cc3c62904922082),(1,p 0x64c62cca69a239cc34529038e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step1925 : Forces 13 101 6 [1,5,0,4,0,2,0,0,0,0,3,0] [] Required := by
  refine priced 10001 [(381,p 0x32631665965728e622414834618830c2),(286,p 0x3263166595d324e61e39482c418820c2),(190,p 0x3263166594d120e61e394824418820c2),(381,p 0x3263166574d120e61a314824418820c2),(95,p 0x326316294a2239ce),(429,p 0x6318)] ?_
  decide +kernel

theorem step1926 : Forces 13 101 6 [1,0,5,4,0,2,0,0,0,0,3,0] [] Required := by
  refine priced 10 [(1,p 0x3263166595d324e622314818a3122082),(1,p 0x64c62cba689e39cc18a50e1882)] ?_
  decide +kernel

theorem step1927 : Forces 13 101 6 [1,0,0,4,5,2,0,0,0,0,3,0] [] Required := by
  refine priced 10002 [(586,p 0x32631665965324e612728739069a3082),(34,p 0x19318b32cae890730839448e1882),(368,p 0x19318b32ba6890730839438e1882),(226,p 0x19318b32ba688e730739438e1882),(118,p 0x19318b32ba678e730739438e1882),(226,p 0xc98c5994d33c739838e1882),(17,p 0x3263165d344739c38a1082),(92,p 0x64c62c5a9421080a1082),(16,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step1928 : Forces 13 101 6 [1,0,0,4,0,2,5,0,0,0,3,0] [] Required := by
  refine priced 10001 [(381,p 0x32631665964b41c520c44829069a3082),(286,p 0x3263166595c941c4a0c3c72905922082),(190,p 0x3263166594c841c420c3c72904922082),(381,p 0x3263166574c841c420c3462904922082),(95,p 0x64c62c529421080a1082),(429,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1929 : Forces 13 101 6 [1,0,0,4,0,2,0,5,0,0,3,0] [] Required := by
  refine priced 10001 [(381,p 0x32631665931282e51cc44829069a3082),(286,p 0x3263166592d282649cc3c72905922082),(190,p 0x32631665925282241cc3c72904922082),(381,p 0x32631665725282241cc3462904922082),(95,p 0x64c62c52941ce70a1082),(429,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1930 : Forces 13 101 6 [1,0,0,4,0,2,0,0,5,0,3,0] [] Required := by
  refine priced 10001 [(217,p 0x32631664c524caa51cc4c729079a3082),(218,p 0x32631664c524caa49cc4c729069a3082),(435,p 0x32631664c524aa649cc3c62904922082),(217,p 0x32631664c5249a641cc3c62904922082),(217,p 0xc98c5992d492678e730629438e1882),(435,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1931 : Forces 13 101 6 [1,0,0,4,0,2,0,0,0,5,3,0] [] Required := by
  refine priced 10001 [(381,p 0x326316318a32cae51cc44829069a3082),(286,p 0x326316318a32ba649cc3c72905922082),(190,p 0x326316318a329a241cc3c72904922082),(381,p 0x326316318a2e9a241cc3462904922082),(95,p 0xc98c5911ce70a1082),(429,p 0x318c0a1082)] ?_
  decide +kernel

theorem step5174 : Forces 13 101 7 [1,0,0,4,0,2,0,0,0,0,3,5] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step57655 : Forces 13 101 10 [1,6,0,4,0,2,0,0,0,0,3,5] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57656 : Forces 13 101 10 [1,6,9,4,0,2,0,0,0,0,3,5] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step57657 : Forces 13 101 10 [1,6,0,4,9,2,0,0,0,0,3,5] [] Required := by
  refine priced 9997 [(392,p 0x32cb2992730839441c834618830c2),(392,p 0x32cae990730739439c834518828c2),(196,p 0x32ca6890730739439c82c418820c2),(1961,p 0x2a9a239ce),(196,p 0x294a2239ce)] ?_
  decide +kernel

theorem step57658 : Forces 13 101 10 [1,6,0,4,0,2,9,0,0,0,3,5] [] Required := by
  refine priced 9997 [(208,p 0x32cb2620e31062649483c718838c2),(313,p 0x32ca64a0e21061e394824418820c2),(521,p 0x32ca64a0e21061e314824418820c2),(312,p 0x32ba6420e21061e314824418820c2),(313,p 0xa5284210)] ?_
  decide +kernel

theorem step109858 : Forces 13 101 11 [1,6,0,4,0,2,0,9,0,0,3,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109859 : Forces 13 101 11 [1,6,10,4,0,2,0,9,0,0,3,5] [] Required := by
  refine priced 10000 [(833,p 0x6592d282649cc4462903146),(834,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step109860 : Forces 13 101 11 [1,6,0,4,10,2,0,9,0,0,3,5] [] Required := by
  refine priced 5000 [(91,p 0x1964c4a0c98730a39449c83c618830c2),(318,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step109861 : Forces 13 101 11 [1,6,0,4,0,2,10,9,0,0,3,5] [] Required := by
  refine priced 13 [(1,p 0x1964b4a04a4e25262239482c418820c2),(1,p 0x65725281e314824418820c2)] ?_
  decide +kernel

theorem step109862 : Forces 13 101 11 [1,6,0,4,0,2,0,9,10,0,3,5] [] Required := by
  refine priced 9999 [(217,p 0x19314918a41324e622394834618830c2),(544,p 0x19314916a41324e62239482c418820c2),(326,p 0x19314916a41324e61e31482c418820c2),(217,p 0xc96a49120e61a314824418820c2)] ?_
  decide +kernel

theorem step176664 : Forces 13 101 12 [1,6,0,4,0,2,0,9,0,10,3,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176665 : Forces 13 101 12 [1,6,11,4,0,2,0,9,0,10,3,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step176666 : Forces 13 101 12 [1,6,0,4,11,2,0,9,0,10,3,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step176667 : Forces 13 101 12 [1,6,0,4,0,2,11,9,0,10,3,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step176668 : Forces 13 101 12 [1,6,0,4,0,2,0,9,11,10,3,5] [] Required := by
  refine priced 25 [(1,p 0x1528e622414834618830c2),(1,p 0x1324e61e39482c418820c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step109863 : Forces 13 101 11 [1,6,0,4,0,2,0,9,0,10,3,5] [] Required := by
  refine splitGap ?_ step176664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176665⟩, True.intro⟩, step176666⟩, True.intro⟩, step176667⟩, True.intro⟩, step176668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57659 : Forces 13 101 10 [1,6,0,4,0,2,0,9,0,0,3,5] [] Required := by
  refine splitGap ?_ step109858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109859⟩, True.intro⟩, step109860⟩, True.intro⟩, step109861⟩, True.intro⟩, step109862⟩, step109863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57660 : Forces 13 101 10 [1,6,0,4,0,2,0,0,9,0,3,5] [] Required := by
  refine priced 4999 [(185,p 0x32629265324e622394834618830c2),(278,p 0x3262925d324e61e394824418820c2),(185,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step57661 : Forces 13 101 10 [1,6,0,4,0,2,0,0,0,9,3,5] [] Required := by
  refine priced 6 [(1,p 0x1955120e61e394824418820c2)] ?_
  decide +kernel

theorem step26363 : Forces 13 101 9 [1,6,0,4,0,2,0,0,0,0,3,5] [] Required := by
  refine splitGap ?_ step57655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57656⟩, True.intro⟩, step57657⟩, True.intro⟩, step57658⟩, step57659⟩, step57660⟩, step57661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11991 : Forces 13 101 8 [1,6,0,4,0,2,0,0,0,0,3,5] [] Required := by
  refine advance 10 12 ?_ step26363
  decide +kernel

theorem step5175 : Forces 13 101 7 [1,6,0,4,0,2,0,0,0,0,3,5] [] Required := by
  refine advance 0 2 ?_ step11991
  decide +kernel

theorem step5176 : Forces 13 101 7 [1,0,6,4,0,2,0,0,0,0,3,5] [] Required := by
  refine priced 10002 [(1111,p 0x65955320e61e314818a3122082),(556,p 0x6554d120e61a294814a3122082),(1111,p 0x2239ce)] ?_
  decide +kernel

theorem step5177 : Forces 13 101 7 [1,0,0,4,6,2,0,0,0,0,3,5] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step5178 : Forces 13 101 7 [1,0,0,4,0,2,6,0,0,0,3,5] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step5179 : Forces 13 101 7 [1,0,0,4,0,2,0,6,0,0,3,5] [] Required := by
  refine priced 40 [(1,p 0x65931282e59cc44829069a3082),(2,p 0x65931282649cc4472906922082),(2,p 0x65525282241cc3462904922082),(1,p 0x294a0a1082)] ?_
  decide +kernel

theorem step5180 : Forces 13 101 7 [1,0,0,4,0,2,0,0,6,0,3,5] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step5181 : Forces 13 101 7 [1,0,0,4,0,2,0,0,0,6,3,5] [] Required := by
  refine priced 10003 [(1429,p 0x32ba241cc3c72905922082),(714,p 0x111ce70a1082),(714,p 0x2239ce)] ?_
  decide +kernel

theorem step1932 : Forces 13 101 6 [1,0,0,4,0,2,0,0,0,0,3,5] [] Required := by
  refine splitGap ?_ step5174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5175⟩, step5176⟩, True.intro⟩, step5177⟩, True.intro⟩, step5178⟩, step5179⟩, step5180⟩, step5181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step596 : Forces 13 101 5 [1,0,0,4,0,2,0,0,0,0,3,0] [] Required := by
  refine splitGap ?_ step1924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1925⟩, step1926⟩, True.intro⟩, step1927⟩, True.intro⟩, step1928⟩, step1929⟩, step1930⟩, step1931⟩, True.intro⟩, step1932⟩
  decide +kernel

theorem step597 : Forces 13 101 5 [1,0,0,0,4,2,0,0,0,0,3,0] [] Required := by
  refine priced 10001 [(64,p 0x64c62ccb2caa49cc24e52269a3082),(191,p 0x64c62ccb2caa49cc24e51e69a3082),(95,p 0x64c62ccb2caa49cc24e51e6962882),(64,p 0x64c62ccb2ca649cc24e51e6962882),(191,p 0x64c62ccb2ca649cc20e51a6962882),(32,p 0x64c62ccb29a239cc1ce51a38e1882),(924,p 0x64c62ccaa9a239cc1ce51a38e1882),(31,p 0x64c62ccaa99e39cc1ce51a38e1882),(160,p 0xc98c5954c842038e1882),(31,p 0x64c62c529421080a1082)] ?_
  decide +kernel

theorem step598 : Forces 13 101 5 [1,0,0,0,0,2,4,0,0,0,3,0] [] Required := by
  refine priced 10002 [(247,p 0x64c62ccb2c98838c4189a279e3882),(103,p 0x64c62ccb2992838841879e4922082),(761,p 0x64c62ccb2992838841879a4922082),(103,p 0x64c62ccaa990838841879a38e1882),(21,p 0x64c62ccaa990838841879238e1882),(61,p 0x64c62ccaa890838841879238e1882),(124,p 0x64c62cba6890838841879238e1882),(123,p 0x19318b14a50842038a1082),(62,p 0xc98c58842038a1082),(123,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step1933 : Forces 13 101 6 [1,0,0,0,0,2,0,4,0,0,3,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb262504c939889e5962882),(1,p 0x64c62ccb24a504c839879a4922082),(1,p 0x64c62cca64a5044739869638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step1934 : Forces 13 101 6 [1,5,0,0,0,2,0,4,0,0,3,0] [] Required := by
  refine priced 10000 [(98,p 0x32631665931282e51cc4513c618830c2),(392,p 0x32631665931282a49cc45134618830c2),(294,p 0x32631665931282649cc44d2c418820c2),(491,p 0x32631665525282241cc34924318818c2),(4607,p 0x6318)] ?_
  decide +kernel

theorem step1935 : Forces 13 101 6 [1,0,5,0,0,2,0,4,0,0,3,0] [] Required := by
  refine priced 10000 [(597,p 0x32631665931282a49cc44d1883162882),(149,p 0x32631665931282649cc44d1883162882),(75,p 0x32631665325282641cc3cb1483122082),(373,p 0x32631665325282241cc34b10830e1882),(75,p 0x32631665325282239cc34b10830e1882),(373,p 0x32631665325282239cc34910830e1882),(74,p 0xc98c5894a441ce14a50e1882)] ?_
  decide +kernel

theorem step1936 : Forces 13 101 6 [1,0,0,5,0,2,0,4,0,0,3,0] [] Required := by
  refine priced 10001 [(381,p 0x32631665931282e51cc44829069a3082),(286,p 0x3263166592d282649cc3c72905922082),(190,p 0x32631665925282241cc3c72904922082),(381,p 0x32631665725282241cc3462904922082),(95,p 0x64c62c52941ce70a1082),(429,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1937 : Forces 13 101 6 [1,0,0,0,5,2,0,4,0,0,3,0] [] Required := by
  refine priced 10002 [(586,p 0x32631665931282649cc24e51e69a3082),(34,p 0x3263166592d282241cc20e51a48e1882),(368,p 0x32631665725282241cc20e51a38e1882),(226,p 0x32631665725282239cc1ce51638e1882),(118,p 0x32631665725281e39cc1ce51638e1882),(226,p 0x19318b32992940f1ce61638e1882),(17,p 0x64c62cb92948739c38a1082),(92,p 0x3263162d4a0a1082),(16,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step1938 : Forces 13 101 6 [1,0,0,0,0,2,5,4,0,0,3,0] [] Required := by
  refine priced 10001 [(481,p 0x32631665931281893894988a27962882),(96,p 0x32631665931281893894988a25962882),(769,p 0x19318b32992940949c69648e1882),(192,p 0x3263165c94a459238e1882),(193,p 0xc98c58b52859238a1082),(577,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step1939 : Forces 13 101 6 [1,0,0,0,0,2,0,4,5,0,3,0] [] Required := by
  refine priced 10001 [(217,p 0x32631664c524629054a39899e79a3082),(218,p 0x32631664c524629054939899e69a3082),(435,p 0x32631664c52452904c939879a4922082),(217,p 0x19318b3262924c839879a4922082),(217,p 0x19318b325a923c739869238e1882),(435,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1940 : Forces 13 101 6 [1,0,0,0,0,2,0,4,0,5,3,0] [] Required := by
  refine priced 9997 [(45,p 0x326316318a3262505cb3989a279a3082),(128,p 0x326316318a3262505cb3988a269a3082),(45,p 0x326316318a32625054a39889e69a3082),(21,p 0x326316318a32625044839889e6922082),(12,p 0x326316318a32625044839889a4922082),(145,p 0x326316318a32625044839879a4922082),(160,p 0x326316318a32525044839879a4922082),(602,p 0x326316318a2e525044839879a4922082),(21,p 0x326316318a2e525044839879a48e1882),(157,p 0x326316318a2e525044839879a38e1882),(20,p 0x326316318a2e4a5044839879a38e1882),(140,p 0xc98c58c6285a5244839879a38e1882),(66,p 0xc98c58c6284a5244839869238e1882),(140,p 0xc98c58c6284a523c739869238e1882),(3298,p 0x6318)] ?_
  decide +kernel

theorem step5182 : Forces 13 101 7 [1,0,0,0,0,2,0,4,0,0,3,5] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step57662 : Forces 13 101 10 [1,6,0,0,0,2,0,4,0,0,3,5] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step109864 : Forces 13 101 11 [1,6,9,0,0,2,0,4,0,0,3,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step109865 : Forces 13 101 11 [1,6,9,10,0,2,0,4,0,0,3,5] [] Required := by
  refine priced 10000 [(833,p 0x6592d282649cc4462903146),(834,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step176669 : Forces 13 101 12 [1,6,9,0,10,2,0,4,0,0,3,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step176670 : Forces 13 101 12 [1,6,9,11,10,2,0,4,0,0,3,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step176671 : Forces 13 101 12 [1,6,9,0,10,2,11,4,0,0,3,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step176672 : Forces 13 101 12 [1,6,9,0,10,2,0,4,11,0,3,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step176673 : Forces 13 101 12 [1,6,9,0,10,2,0,4,0,11,3,5] [] Required := by
  refine priced 9999 [(714,p 0x64c4a0992730839468c41862083102),(1429,p 0x264a504473982108)] ?_
  decide +kernel

theorem step109866 : Forces 13 101 11 [1,6,9,0,10,2,0,4,0,0,3,5] [] Required := by
  refine splitGap ?_ step176669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176670⟩, True.intro⟩, True.intro⟩, step176671⟩, True.intro⟩, step176672⟩, step176673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109867 : Forces 13 101 11 [1,6,9,0,0,2,10,4,0,0,3,5] [] Required := by
  refine collision 0 3 5 8 16 ?_
  decide +kernel

theorem step109868 : Forces 13 101 11 [1,6,9,0,0,2,0,4,10,0,3,5] [] Required := by
  refine priced 40 [(1,p 0x19314918a41324e62268c41862083102),(3,p 0x19314918a41324e62268c41842082102),(2,p 0x5a944483986922106)] ?_
  decide +kernel

theorem step176674 : Forces 13 101 12 [1,6,9,0,0,2,0,4,0,10,3,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step176675 : Forces 13 101 12 [1,6,9,11,0,2,0,4,0,10,3,5] [] Required := by
  refine priced 16 [(1,p 0xc96941120e61a3148),(3,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step176676 : Forces 13 101 12 [1,6,9,0,11,2,0,4,0,10,3,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step176677 : Forces 13 101 12 [1,6,9,0,0,2,11,4,0,10,3,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step176678 : Forces 13 101 12 [1,6,9,0,0,2,0,4,11,10,3,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step109869 : Forces 13 101 11 [1,6,9,0,0,2,0,4,0,10,3,5] [] Required := by
  refine splitGap ?_ step176674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176675⟩, step176676⟩, True.intro⟩, step176677⟩, True.intro⟩, step176678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57663 : Forces 13 101 10 [1,6,9,0,0,2,0,4,0,0,3,5] [] Required := by
  refine splitGap ?_ step109864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109865⟩, step109866⟩, True.intro⟩, step109867⟩, True.intro⟩, step109868⟩, step109869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109870 : Forces 13 101 11 [1,6,0,9,0,2,0,4,0,0,3,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109871 : Forces 13 101 11 [1,6,10,9,0,2,0,4,0,0,3,5] [] Required := by
  refine priced 10000 [(833,p 0x6592d282649cc4462903146),(834,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step109872 : Forces 13 101 11 [1,6,0,9,10,2,0,4,0,0,3,5] [] Required := by
  refine priced 5000 [(91,p 0x1964c4a0c98730a39449c83c618830c2),(318,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step109873 : Forces 13 101 11 [1,6,0,9,0,2,10,4,0,0,3,5] [] Required := by
  refine priced 9998 [(83,p 0x1964c4a0624e312626494844818840c2),(306,p 0x1964c4a0624e312626414834618830c2),(83,p 0x1964c4a05a4e2d2626414834618830c2),(278,p 0x65325281a294824318818c2),(472,p 0x194c94a0314a24318818c2),(278,p 0x194c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step109874 : Forces 13 101 11 [1,6,0,9,0,2,0,4,10,0,3,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e622394834418820c2)] ?_
  decide +kernel

theorem step176679 : Forces 13 101 12 [1,6,0,9,0,2,0,4,0,10,3,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176680 : Forces 13 101 12 [1,6,11,9,0,2,0,4,0,10,3,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step176681 : Forces 13 101 12 [1,6,0,9,11,2,0,4,0,10,3,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step176682 : Forces 13 101 12 [1,6,0,9,0,2,11,4,0,10,3,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step176683 : Forces 13 101 12 [1,6,0,9,0,2,0,4,11,10,3,5] [] Required := by
  refine priced 9999 [(769,p 0x1320e61e31482c418820c2),(769,p 0x1320e61e314824418820c2),(770,p 0x1ce7162948)] ?_
  decide +kernel

theorem step109875 : Forces 13 101 11 [1,6,0,9,0,2,0,4,0,10,3,5] [] Required := by
  refine splitGap ?_ step176679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176680⟩, True.intro⟩, step176681⟩, True.intro⟩, step176682⟩, True.intro⟩, step176683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57664 : Forces 13 101 10 [1,6,0,9,0,2,0,4,0,0,3,5] [] Required := by
  refine splitGap ?_ step109870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109871⟩, True.intro⟩, step109872⟩, True.intro⟩, step109873⟩, True.intro⟩, step109874⟩, step109875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109876 : Forces 13 101 11 [1,6,0,0,9,2,0,4,0,0,3,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step264532 : Forces 13 101 13 [1,6,10,0,9,2,0,4,0,0,3,5] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step264533 : Forces 13 101 13 [1,6,10,12,9,2,0,4,0,0,3,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step264534 : Forces 13 101 13 [1,6,10,0,9,2,12,4,0,0,3,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step264535 : Forces 13 101 13 [1,6,10,0,9,2,0,4,12,0,3,5] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step354515 : Forces 13 101 14 [1,6,10,0,9,2,0,4,0,12,3,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step354516 : Forces 13 101 14 [1,6,10,13,9,2,0,4,0,12,3,5] [] Required := by
  refine priced 9999 [(714,p 0x3262504c939841ca),(1429,p 0x1325282239cc)] ?_
  decide +kernel

theorem step354517 : Forces 13 101 14 [1,6,10,0,9,2,13,4,0,12,3,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step354518 : Forces 13 101 14 [1,6,10,0,9,2,0,4,13,12,3,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step264536 : Forces 13 101 13 [1,6,10,0,9,2,0,4,0,12,3,5] [] Required := by
  refine splitGap ?_ step354515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354516⟩, True.intro⟩, True.intro⟩, step354517⟩, True.intro⟩, step354518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176684 : Forces 13 101 12 [1,6,10,0,9,2,0,4,0,0,3,5] [] Required := by
  refine splitGap ?_ step264532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264533⟩, True.intro⟩, True.intro⟩, step264534⟩, True.intro⟩, step264535⟩, step264536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109877 : Forces 13 101 11 [1,6,10,0,9,2,0,4,0,0,3,5] [] Required := by
  refine advance 4 6 ?_ step176684
  decide +kernel

theorem step109878 : Forces 13 101 11 [1,6,0,10,9,2,0,4,0,0,3,5] [] Required := by
  refine priced 5000 [(91,p 0x1964c4a0c98730a39449c83c618830c2),(318,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step109879 : Forces 13 101 11 [1,6,0,0,9,2,10,4,0,0,3,5] [] Required := by
  refine priced 16 [(1,p 0x1964c4a0524e252612929134518828c2),(2,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step109880 : Forces 13 101 11 [1,6,0,0,9,2,0,4,10,0,3,5] [] Required := by
  refine priced 10005 [(323,p 0x19314918a4172ce612729134618830c2),(645,p 0x19314918a41324e610728d34418820c2),(967,p 0x18c6)] ?_
  decide +kernel

theorem step264537 : Forces 13 101 13 [1,6,0,0,9,2,0,4,0,10,3,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step264538 : Forces 13 101 13 [1,6,12,0,9,2,0,4,0,10,3,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step264539 : Forces 13 101 13 [1,6,0,12,9,2,0,4,0,10,3,5] [] Required := by
  refine priced 9998 [(278,p 0x64c4a0c96730939441c834618830c2),(555,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step264540 : Forces 13 101 13 [1,6,0,0,9,2,12,4,0,10,3,5] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step264541 : Forces 13 101 13 [1,6,0,0,9,2,0,4,12,10,3,5] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step176685 : Forces 13 101 12 [1,6,0,0,9,2,0,4,0,10,3,5] [] Required := by
  refine splitGap ?_ step264537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264538⟩, step264539⟩, True.intro⟩, True.intro⟩, step264540⟩, True.intro⟩, step264541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109881 : Forces 13 101 11 [1,6,0,0,9,2,0,4,0,10,3,5] [] Required := by
  refine advance 4 6 ?_ step176685
  decide +kernel

theorem step57665 : Forces 13 101 10 [1,6,0,0,9,2,0,4,0,0,3,5] [] Required := by
  refine splitGap ?_ step109876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109877⟩, step109878⟩, True.intro⟩, True.intro⟩, step109879⟩, True.intro⟩, step109880⟩, step109881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57666 : Forces 13 101 10 [1,6,0,0,0,2,9,4,0,0,3,5] [] Required := by
  refine priced 10005 [(233,p 0x32c98940c49c624c4d33c618830c2),(232,p 0x32c96940949c4a4c44d24418820c2),(930,p 0xca64a5034b1c318818c2),(931,p 0xba64a503491c318818c2)] ?_
  decide +kernel

theorem step57667 : Forces 13 101 10 [1,6,0,0,0,2,0,4,9,0,3,5] [] Required := by
  refine priced 10002 [(354,p 0x32629231482649cc4cf34618830c2),(88,p 0x32629231482649cc44d34418820c2),(664,p 0x3262922d482649cc44d24418820c2),(89,p 0x3262922d482641cc34d24418820c2)] ?_
  decide +kernel

theorem step109882 : Forces 13 101 11 [1,6,0,0,0,2,0,4,0,9,3,5] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step109883 : Forces 13 101 11 [1,6,10,0,0,2,0,4,0,9,3,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step176686 : Forces 13 101 12 [1,6,0,10,0,2,0,4,0,9,3,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176687 : Forces 13 101 12 [1,6,11,10,0,2,0,4,0,9,3,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step406647 : Forces 13 101 15 [1,6,0,10,11,2,0,4,0,9,3,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step406648 : Forces 13 101 15 [1,6,14,10,11,2,0,4,0,9,3,5] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step406649 : Forces 13 101 15 [1,6,0,10,11,2,14,4,0,9,3,5] [] Required := by
  refine priced 10004 [(417,p 0x19312818938b4984a4a34618830c2),(1666,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step406650 : Forces 13 101 15 [1,6,0,10,11,2,0,4,14,9,3,5] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step354519 : Forces 13 101 14 [1,6,0,10,11,2,0,4,0,9,3,5] [] Required := by
  refine splitGap ?_ step406647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406649⟩, True.intro⟩, step406650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264542 : Forces 13 101 13 [1,6,0,10,11,2,0,4,0,9,3,5] [] Required := by
  refine advance 4 6 ?_ step354519
  decide +kernel

theorem step176688 : Forces 13 101 12 [1,6,0,10,11,2,0,4,0,9,3,5] [] Required := by
  refine advance 9 11 ?_ step264542
  decide +kernel

theorem step176689 : Forces 13 101 12 [1,6,0,10,0,2,11,4,0,9,3,5] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step176690 : Forces 13 101 12 [1,6,0,10,0,2,0,4,11,9,3,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109884 : Forces 13 101 11 [1,6,0,10,0,2,0,4,0,9,3,5] [] Required := by
  refine splitGap ?_ step176686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176687⟩, True.intro⟩, step176688⟩, True.intro⟩, step176689⟩, True.intro⟩, step176690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109885 : Forces 13 101 11 [1,6,0,0,10,2,0,4,0,9,3,5] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step109886 : Forces 13 101 11 [1,6,0,0,0,2,10,4,0,9,3,5] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step109887 : Forces 13 101 11 [1,6,0,0,0,2,0,4,10,9,3,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57668 : Forces 13 101 10 [1,6,0,0,0,2,0,4,0,9,3,5] [] Required := by
  refine splitGap ?_ step109882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109883⟩, step109884⟩, step109885⟩, True.intro⟩, step109886⟩, True.intro⟩, step109887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26364 : Forces 13 101 9 [1,6,0,0,0,2,0,4,0,0,3,5] [] Required := by
  refine splitGap ?_ step57662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57663⟩, step57664⟩, step57665⟩, True.intro⟩, step57666⟩, True.intro⟩, step57667⟩, step57668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11992 : Forces 13 101 8 [1,6,0,0,0,2,0,4,0,0,3,5] [] Required := by
  refine advance 10 12 ?_ step26364
  decide +kernel

theorem step5183 : Forces 13 101 7 [1,6,0,0,0,2,0,4,0,0,3,5] [] Required := by
  refine advance 0 2 ?_ step11992
  decide +kernel

theorem step5184 : Forces 13 101 7 [1,0,6,0,0,2,0,4,0,0,3,5] [] Required := by
  refine priced 10000 [(345,p 0x65931282649cc44d18831a3082),(517,p 0x6592d282649cc44d1883122082),(172,p 0x65525282241cc34910830e1882),(518,p 0x65325282241cc34910830e1882),(172,p 0x65325281e39cc34910830e1882)] ?_
  decide +kernel

theorem step5185 : Forces 13 101 7 [1,0,0,6,0,2,0,4,0,0,3,5] [] Required := by
  refine priced 40 [(1,p 0x65931282e59cc44829069a3082),(2,p 0x65931282649cc4472906922082),(2,p 0x65525282241cc3462904922082),(1,p 0x294a0a1082)] ?_
  decide +kernel

theorem step5186 : Forces 13 101 7 [1,0,0,0,6,2,0,4,0,0,3,5] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step5187 : Forces 13 101 7 [1,0,0,0,0,2,6,4,0,0,3,5] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step5188 : Forces 13 101 7 [1,0,0,0,0,2,0,4,6,0,3,5] [] Required := by
  refine priced 9999 [(833,p 0x64c52462904c939889e5962882),(278,p 0x64c52462904c939889a4922082),(278,p 0x739c38a1082)] ?_
  decide +kernel

theorem step5189 : Forces 13 101 7 [1,0,0,0,0,2,0,4,0,6,3,5] [] Required := by
  refine priced 5001 [(682,p 0x325a5044839889a4922082),(227,p 0x4a5244839869a48e1882)] ?_
  decide +kernel

theorem step1941 : Forces 13 101 6 [1,0,0,0,0,2,0,4,0,0,3,5] [] Required := by
  refine splitGap ?_ step5182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5183⟩, step5184⟩, step5185⟩, step5186⟩, True.intro⟩, step5187⟩, True.intro⟩, step5188⟩, step5189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step599 : Forces 13 101 5 [1,0,0,0,0,2,0,4,0,0,3,0] [] Required := by
  refine splitGap ?_ step1933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1934⟩, step1935⟩, step1936⟩, step1937⟩, True.intro⟩, step1938⟩, True.intro⟩, step1939⟩, step1940⟩, True.intro⟩, step1941⟩
  decide +kernel

end Pure13L101
